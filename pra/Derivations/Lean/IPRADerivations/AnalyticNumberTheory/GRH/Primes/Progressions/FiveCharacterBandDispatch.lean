import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.FiveCharacterFixedBand
import IPRADerivations.Foundations.BoundedSyntaxBackwardInduction

/-! Select the modulus-five real band inside the original report
with the modulus still a free arithmetic variable. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterBandDispatch
open_ipra
open LeanProofs.IPRA.Analysis
open PrincipalPoleOrdinateFloor (height)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open CountedGridResolutionTerm (resolutionT)
open RetainedReportVertexMinimum (minimumAt subst_minimumAt)
open RetainedNearRealAxisReport (scaledWidth)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def band (S H j : PTm n) := scaledWidth (num 5) zero (num 512)*height j (S*H)

ipra_subst band [scaledWidth,RetainedTaylorValueLipschitz.cap,RetainedTaylorDegreeBudget.subst_magnitude,
  RetainedTaylorDegreeBudget.subst_outerNumerator,height,Foundations.GapDecision.zabs,Probability.Variance.ad,
  PTm.subst_mul,PTm.subst_add,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num]

def outside (q S H j : PTm n) : Fm PTm n := neg (q ≐ num 5) ⋎ lt S (band S H j)

private def query (q y N S i j : PTm n) : Fm PTm n :=
  let J := reportJT q y
  let H := J+num 8
  le (band S H j) S ⟶ minimumAt q J (resolutionT q (reportLT N) H) S H i j

ipra_subst query [subst_band,subst_reportJT,subst_reportLT,subst_minimumAt,
  PrincipalTaylorPrescribedAcceptance.subst_resolutionT,subst_le,PTm.subst_add,PTm.subst_num]

theorem minimum_of_outside (q y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] outside q S H j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  intro J H T prior
  refine (eq_or_ne q (num 5)).orE ?_ (prior.wk.impE (.orI₁ Prf.hyp0))
  let Δ := (q ≐ num 5) :: Γ
  have literal : Δ ⊢[PRAAx] query (num 5) y N S i j :=
    .impI (FiveCharacterFixedBand.minimum y N S i j hS.wk.wk half.wk.wk right.wk.wk Prf.hyp0)
  let up (v : PTm n) := Syn.shift v
  let P := query (var 0) (up y) (up N) (up S) (up i) (up j)
  have inst (v : PTm n) : P.subst (Syn.inst v) = query v y N S i j := by
    simp only [up,P,subst_query,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  have selected : Δ ⊢[PRAAx] query q y N S i j := inst q ▸
    Foundations.BoundedSyntaxBackwardInduction.inst_congr P Prf.hyp0.eqSymm ((inst (num 5)).symm ▸ literal)
  exact (lt_or_le S (band S H j)).orE (prior.wk.wk.impE (.orI₂ Prf.hyp0)) (selected.wk.impE Prf.hyp0)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterBandDispatch
