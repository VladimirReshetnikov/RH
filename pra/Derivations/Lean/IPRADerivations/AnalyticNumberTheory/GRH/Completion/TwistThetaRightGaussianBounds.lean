import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianParityVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianReadback

/-! Unit and inverse-cubic bounds on the actual Gaussian time observations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGaussianBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open TwistThetaGaussianEnvelope (envelope cubic_envelope weightNumerator weightDenominator)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaGaussianReadback (weight_readback)
open TwistThetaGaussianSchedule (pi_guard piNumerator piDenominator)
open TwistThetaOriginalGaussian (piClock weightCutoff weight_cutoff_guard weight_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual finite parity-weighted sample obeys the unit and
inverse-cubic envelopes at every positive rational time. -/
theorem sample_bounds (A V j z p : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] bounded (sample A V j z p) one one ⋏
      bounded (sample A V j z p) (pw V (num 3)) (pw A (num 3)) := by
  let t := piClock A z p
  let K := weightCutoff A z p
  let U := piNumerator t
  let W := piDenominator t
  let C := weightNumerator A V U W j K
  let D := weightDenominator A V U W j K
  have pi := pi_guard (Γ := Γ) t
  have hK := weight_cutoff_guard (Γ := Γ) A z p
  have envelope := envelope A V U W j K hV pi.andE₁ pi.andE₂ hj hK
  have cube := cubic_envelope A V U W j K hV pi.andE₁ pi.andE₂ hj hK
  have read := (weight_at A V j z p hV).eqTrans
    (weight_readback A V U W j K hV pi.andE₁ pi.andE₂ hK)
  have cap := bound_congr read.eqSymm (.eqRefl C) (.eqRefl D) (radius_bounded C D envelope.andE₁)
  exact .andI (bounded_radius_mono _ _ _ _ _ envelope.andE₁ (le_refl one)
    (le_congr (Common.mul_one_right C).eqSymm (one_mul D).eqSymm envelope.andE₂.andE₁) cap)
    (bounded_radius_mono _ _ _ _ _ envelope.andE₁ (pw_one_le hA (num 3))
      (le_congr (mul_comm _ _) (.eqRefl _) cube) cap)

#print axioms sample_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGaussianBounds
