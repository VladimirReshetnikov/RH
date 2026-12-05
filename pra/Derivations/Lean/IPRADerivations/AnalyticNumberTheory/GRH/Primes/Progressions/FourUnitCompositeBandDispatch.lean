import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.FourUnitFixedBandReport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourUnitCharacterCertificates
import IPRADerivations.Foundations.BoundedSyntaxBackwardInduction

/-! Decide the three composite four-unit moduli in the original arithmetic.
Use each modulus's exact near-real width in both the branch and the residual. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCompositeBandDispatch
open_ipra
open LeanProofs.IPRA.Analysis
open PrincipalPoleOrdinateFloor (height)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open CountedGridResolutionTerm (resolutionT)
open RetainedReportVertexMinimum (minimumAt subst_minimumAt)
open RetainedNearRealAxisReport (scaledWidth)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def band (q S H j : PTm n) := scaledWidth q zero (num 512)*height j (S*H)

ipra_subst band [scaledWidth,RetainedTaylorValueLipschitz.cap,RetainedTaylorDegreeBudget.subst_magnitude,
  RetainedTaylorDegreeBudget.subst_outerNumerator,height,Foundations.GapDecision.zabs,Probability.Variance.ad,
  PTm.subst_mul,PTm.subst_add,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_num]

def outside (q S H j : PTm n) : Fm PTm n :=
  ((neg (q ≐ num 8) ⋏ neg (q ≐ num 10)) ⋏ neg (q ≐ num 12)) ⋎ lt S (band q S H j)

private def query (q y N S i j : PTm n) : Fm PTm n :=
  let J := reportJT q y
  let H := J+num 8
  le (band q S H j) S ⟶ minimumAt q J (resolutionT q (reportLT N) H) S H i j

ipra_subst query [subst_band,subst_reportJT,subst_reportLT,subst_minimumAt,
  PrincipalTaylorPrescribedAcceptance.subst_resolutionT,subst_le,PTm.subst_add,PTm.subst_num]

private theorem move {a b : PTm n} (y N S i j : PTm n) (e : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] query a y N S i j) : Γ ⊢[PRAAx] query b y N S i j := by
  let up (v : PTm n) := Syn.shift v
  let P := query (var 0) (up y) (up N) (up S) (up i) (up j)
  have inst (v : PTm n) : P.subst (Syn.inst v) = query v y N S i j := by
    simp only [up,P,subst_query,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact inst b ▸ Foundations.BoundedSyntaxBackwardInduction.inst_congr P e ((inst a).symm ▸ h)

private theorem dispatch (q y N S i j : PTm n)
    (eight : Γ ⊢[PRAAx] query (num 8) y N S i j)
    (ten : Γ ⊢[PRAAx] query (num 10) y N S i j)
    (twelve : Γ ⊢[PRAAx] query (num 12) y N S i j) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] outside q S H j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  intro J H T prior
  let X := band q S H j
  refine (lt_or_le S X).orE (prior.wk.impE (.orI₂ Prf.hyp0)) ?_
  let Δ := le X S :: Γ
  have narrow : Δ ⊢[PRAAx] le X S := Prf.hyp0
  refine (eq_or_ne (Γ := Δ) q (num 8)).orE ?_ ?_
  · exact (move y N S i j Prf.hyp0.eqSymm eight.wk.wk).impE narrow.wk
  · let Δ₈ := neg (q ≐ num 8) :: Δ
    refine (eq_or_ne (Γ := Δ₈) q (num 10)).orE ?_ ?_
    · exact (move y N S i j Prf.hyp0.eqSymm ten.wk.wk.wk).impE narrow.wk.wk
    · let Δ₁₀ := neg (q ≐ num 10) :: Δ₈
      refine (eq_or_ne (Γ := Δ₁₀) q (num 12)).orE ?_ ?_
      · exact (move y N S i j Prf.hyp0.eqSymm twelve.wk.wk.wk.wk).impE narrow.wk.wk.wk
      · exact prior.wk.wk.wk.wk.impE (.orI₁ (.andI (.andI hyp2 Prf.hyp1) Prf.hyp0))

/-- The endpoint only needs its previous minimum outside the three exact bands. -/
theorem minimum_of_outside (q y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] outside q S H j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  apply dispatch q y N S i j
  · exact .impI (FourUnitFixedBandReport.minimum 8 2 5 FourUnitCharacterCertificates.eight
      y N S i j hS.wk half.wk right.wk Prf.hyp0)
  · exact .impI (FourUnitFixedBandReport.minimum 10 2 7 FourUnitCharacterCertificates.ten
      y N S i j hS.wk half.wk right.wk Prf.hyp0)
  · exact .impI (FourUnitFixedBandReport.minimum 12 4 7 FourUnitCharacterCertificates.twelve
      y N S i j hS.wk half.wk right.wk Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCompositeBandDispatch
