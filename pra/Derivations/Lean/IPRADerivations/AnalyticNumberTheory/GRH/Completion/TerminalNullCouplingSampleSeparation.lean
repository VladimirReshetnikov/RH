import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstCollect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridSeparation

/-! Compare a row with one coordinate of a sparse polynomial at a single
adaptive node. Collecting the sparse terms makes the grid test apply even
when several terms have the same exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientFunction : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  entry (coeff (fstT u) (sndT u) (fstT v) (var 0)) (sndT v)

theorem coefficient_function_at (q F P i l : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientFunction i (pairT (pairT q F) (pairT P l)) ≐
      entry (coeff q F P i) l := by
  ipra_eval [coefficientFunction,subst_entry,subst_coeff]

def sampleNode (f : PTm 2) (p H d W x F P l : PTm n) :=
  VectorGrid.node f coefficientFunction p d W x (pairT (pairT (pw p (succ H)) F) (pairT P l))
ipra_subst sampleNode [VectorGrid.subst_node]

theorem sample_separate (f : PTm 2) (p H d W x F P l R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] bounded P R) (hW : Γ ⊢[PRAAx] lt R W)
    (hi : Γ ⊢[PRAAx] lt i W) (hen : Γ ⊢[PRAAx] le (VectorGrid.depth d W zero) (succ H)) :
    let q := pw p (succ H)
    let z := sampleNode f p H d W x F P l
    (Γ ⊢[PRAAx] rem (VectorGrid.value f W x z) q ≐ entry (eval q F P z) l) →
      (Γ ⊢[PRAAx] rem (inst2 f i x) (pw p d) ≐ rem (entry (coeff q F P i) l) (pw p d)) := by
  intro q z eq
  let y := pairT (pairT q F) (pairT P l)
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have pos := Common.pos_of_two_le hp.andE₁
  refine Prf.eqTrans ?_ (congrAp2 remF (coefficient_function_at q F P i l) (.eqRefl _))
  refine VectorGrid.separate f coefficientFunction p d W x y i pos hi ?_
  refine VectorGrid.lower pos hen (eq.eqTrans (collect coefficientFunction q F P l z W R y
    hq hl h hW ?_).eqSymm)
  unfold y
  ipra_enter [_hj] using [subst_pairT]
  exact coefficient_function_at _ _ _ _ _

#print axioms coefficient_function_at
#print axioms subst_sampleNode
#print axioms sample_separate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
