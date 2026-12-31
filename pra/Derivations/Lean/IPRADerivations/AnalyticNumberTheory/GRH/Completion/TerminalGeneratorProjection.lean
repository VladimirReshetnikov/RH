import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMixed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceFamily

/-! Transfer trace estimates through the literal source products and
sums. A single root query and one embedding label are shared by all
the factors of a projection. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSeparatedDeflation (separation)
open TerminalGeneratorMixed (targets mixed at_sample)
open TerminalGeneratorHankel (images close)
open TerminalGeneratorRank (denominator)
open TerminalGeneratorReadback (charge)
open TerminalTraceEvaluation (sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def query (A m H Q D i z R : PTm n) :=
  length A ≐ m ⋏ le one H ⋏ le one Q ⋏ images A m H ⋏ separation A Q ⋏
    le (denominator m H Q) D ⋏ close A m D ⋏ lt i m ⋏ le one R ⋏ le R D ⋏
    distanceBounded z (entry A i) one R

def source (A m D B U : PTm n) := le one (fstT U) ⋏ images (targets U m) m B ⋏ mixed A U m D
def target (U m i : PTm n) := entry (targets U m) i

ipra_subst query
ipra_subst source
ipra_subst target

theorem controls {A m H Q D i z R : PTm n} (h : Γ ⊢[PRAAx] query A m H Q D i z R) :
    Γ ⊢[PRAAx] le one m ⋏ le one R := by
  have t := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI (le_trans (Common.one_le_succ _) t.andE₁) t.andE₂.andE₁

theorem read {A m H Q D i z R U B x : PTm n} (h : Γ ⊢[PRAAx] query A m H Q D i z R)
    (s : Γ ⊢[PRAAx] source A m D B U) (e : Γ ⊢[PRAAx] x ≐ sample A m U z) :
    Γ ⊢[PRAAx] approx x (target U m i) (charge m H Q B) B R := by
  unfold query at h
  ipra_rcases h as ⟨ha,hH,hQ,a,sep,pay,ok,hi,hR,hr,near⟩
  have hv := s.andE₂.andE₁
  ipra_specialize hv at i as b with [hi] using [images]
  exact transport e (.eqRefl _) (.andI
    (at_sample _ _ _ _ _ _ _ _ _ _ ha hH hQ a sep pay ok s.andE₁ hv s.andE₂.andE₂ hi hR hr near) b)

#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection
