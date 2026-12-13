import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramVariation

/-! Read a bound for the original reference table at its own label. This uses the advance grid and avoids any assumption on the height of the inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open MetricTactics (distance_refl)
open TerminalTraceGram (Data)
open TerminalGeneratorFilling (filling rect row subst_rect at_cell)
open TerminalGeneratorProjection (query)
open TerminalGeneratorReference (comparison)
open TerminalGeneratorSchedule (traces)
open TerminalGeneratorSide (runBound)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorRank (denominator)
open TerminalLatticeSource (observed radius gap)
open TerminalRowGramVariation (entriesBounded rowBound)

section

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem radius_of_rect (X Y b m E B R : PTm n) (h : Γ ⊢[PRAAx] rect X Y b m E B R) :
    Γ ⊢[PRAAx] entriesBounded Y b m B := by
  unfold entriesBounded rowBound
  ipra_enter [hi,hj] with [h] using [subst_rect,subst_cell]
  exact (at_cell h hi hj).andE₂

theorem query_label (A m H Q D i : PTm n) (a : Γ ⊢[PRAAx] traces A m H Q D)
    (hd : Γ ⊢[PRAAx] le one D) (pay : Γ ⊢[PRAAx] le (denominator m H Q) D)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] query A m H Q D i (entry A i) one := by
  unfold traces at a
  ipra_rcases a as ⟨ha,hH,hQ,images,sep,close⟩
  exact .andI ha (.andI hH (.andI hQ (.andI images (.andI sep (.andI pay
    (.andI close (.andI hi (.andI (le_refl _) (.andI hd (distance_refl (le_refl _)))))))))))

end

variable {Γ : List (Fm PTm 1)}
variable (a : Data 1) (L r K J V u i : PTm 1)

def referenceRadius := runBound (limit a.generator a.degree L) a.group a.support a.coordinates K

theorem reference_radius (ha : Γ ⊢[PRAAx] admissible a) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hx : Γ ⊢[PRAAx] le one a.support) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (hu : Γ ⊢[PRAAx] le (advanceGrid a L K J V) u) :
    Γ ⊢[PRAAx] entriesBounded (referenceAt a L r u i) (a.rows*a.classes) a.columns
      (referenceRadius a L K) := by
  let H := radius a.generator a.degree
  let Q := divisor (gap a.generator a.degree)
  let D := succ (TerminalGeneratorSchedule.charge a.degree H Q (targetFor a L K J V))
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rk⟩
  have hd : Γ ⊢[PRAAx] le one D := Common.one_le_succ _
  have pay : Γ ⊢[PRAAx] le (denominator a.degree H Q) D :=
    le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_succ_self _)
  have t := generator a.generator a.degree D u hm int rk hd (le_trans (le_add_right _ _) hu)
  have q := query_label _ _ _ _ _ i t hd pay hi
  have w := pool_ready a.generator a.degree L D u (limit a.generator a.degree L)
    hm int rk hd hu (le_refl _)
  have src := family_sources _ _ _ _ _ a.original a.classes a.coordinates a.columns a.group a.support r w
  have c := comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hx hr src
  have rows := TerminalGeneratorFilling.rows _ _ _ _ _ _ _ _ _ _ _ hb (le_refl one) hf c
  exact radius_of_rect _ _ _ _ _ _ _ rows

#print axioms radius_of_rect
#print axioms query_label
#print axioms reference_radius

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
