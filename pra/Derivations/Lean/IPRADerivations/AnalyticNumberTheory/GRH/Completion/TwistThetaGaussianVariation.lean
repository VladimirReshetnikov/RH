import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianShiftIdentity
import IPRADerivations.Analysis.Exponential.Names.LocalEstimates.GaussianExponentialSmallPerturbation

/-! A finite polynomial bound for independent observations of the
original reciprocal Gaussian at two nearby rational points. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalHorner (canonical qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power_zero bound_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianNamedSmallPerturbationTransport (budgetNumerator budgetDenominator
  prefactorSamples correctionSamples independent_error)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaGaussianEnvelope (weightNumerator weightDenominator envelope)
open TwistThetaGaussianReadback (weight_readback)
open TwistThetaOriginalGaussian (weightF weightData positiveData piClock weightCutoff weight_at weight_cutoff_guard)
open TwistThetaGaussianShiftIdentity (piBound argumentF signedExpF argument radius signedExpData
  squareIncrement weight_signed literal_shift_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_sample (A B x p : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] canonical (ap2 weightF p (weightData A B x)) ⋏ bounded (ap2 weightF p (weightData A B x)) one one := by
  let t := piClock A x p
  let K := weightCutoff A x p
  let C := weightNumerator A B (piNumerator t) (piDenominator t) zero K
  let D := weightDenominator A B (piNumerator t) (piDenominator t) zero K
  have canon := GaussianNameReciprocal.name_canonical (Γ := Γ) signedExpF zero (positiveData A B x) p
  have guard := pi_guard (Γ := Γ) t
  have hK := weight_cutoff_guard (Γ := Γ) A x p
  ipra_rcases (envelope A B (piNumerator t) (piDenominator t) zero K hB guard.andE₁ guard.andE₂
    (zero_le one) hK) as ⟨hD, hUnit, _square⟩
  have direct := (weight_at A B zero x p hB).eqTrans
    (weight_readback A B (piNumerator t) (piDenominator t) zero K hB guard.andE₁ guard.andE₂ hK)
  have first := (qmul_congr (power_zero (radiusPoint A B)) (.eqRefl _)).eqTrans
    (GaussianPolynomialDeterminantTerms.one_mul_canonical _ canon)
  refine .andI canon (bounded_radius_mono _ C D one one hD (le_refl one) ?_ ?_)
  · exact le_congr (Common.mul_one_right C).eqSymm (one_mul D).eqSymm hUnit
  · exact bound_congr (first.eqSymm.eqTrans direct).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded C D hD)

private theorem unit_prefactor (A B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] prefactorSamples weightF (weightData A B x) one := by
  ipra_enter with [hB] using [TwistThetaOriginalGaussian.subst_weightData]
  exact unit_sample (Syn.shift A) (Syn.shift B) (Syn.shift x) (var 0) hB

private theorem correction_at (A B x p : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (A*piBound x) B) :
    Γ ⊢[PRAAx] distanceBounded (ap2 signedExpF p (signedExpData true A B x)) qone (num 3*(A*piBound x)) B := by
  let R := radius A x
  let pp := GaussianRadiusExponentialName.inputPrecision R p
  have term := (GaussianPiRationalScale.sample_bound_and_canonical true A B A pp x hB).andE₁
  exact distance_congr (GaussianRadiusExponentialName.sample_at argumentF R p (argument true A B x)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianExponentialSmallPerturbation.finite_perturbation _ _ _ _ hB small term)

private theorem small_correction (A B x : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (A*piBound x) B) :
    Γ ⊢[PRAAx] correctionSamples signedExpF (signedExpData true A B x) (A*piBound x) B := by
  ipra_enter with [hB, small] using [TwistThetaGaussianShiftIdentity.subst_signedExpData, GaussianNameBounds.subst_U]
  exact correction_at (Syn.shift A) (Syn.shift B) (Syn.shift x) (var 0) hB small

/-- The observations at A/B and (A+E)/B differ by at most
`3*E*(2*A+E)*piBound/B² + 2^(-p) + 2^(-q)`. -/
theorem original_gaussian_variation (A E B x p q : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (squareIncrement A E*piBound x) (B*B)) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 weightF p (weightData (A+E) B x)) (ap2 weightF q (weightData A B x))
      (budgetNumerator p q (squareIncrement A E*piBound x) (B*B) one)
      (budgetDenominator p q (B*B)) := by
  let G := squareIncrement A E
  let D := B*B
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hB] using [D]
  have eq := literal_shift_product A E B x hB
  have near := small_correction G D x hD small
  have regular : Γ ⊢[PRAAx] pointCN weightF (weightData A B x) := by
    have eq := weight_signed A B x hB
    ipra_name_regular with [eq]
  exact independent_error weightF signedExpF weightF _ _ _ one (G*piBound x) D p q hD regular
    (unit_prefactor A B x hB) near eq

#print axioms unit_sample
#print axioms original_gaussian_variation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianVariation
