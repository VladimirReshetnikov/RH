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

/-- A positive address at least two admits the degree-six Taylor
estimate at its own original sampling clock. -/
theorem inverse_eleventh (A V j z p : PTm n)
    (hA : Γ ⊢[PRAAx] le two A) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] bounded (sample A V j z p) (Products.fact (num 6)*pw V (num 11)) (pw A (num 11)) := by
  let t := piClock A z p
  let K := weightCutoff A z p
  let U := piNumerator t
  let W := piDenominator t
  let M := GaussianNameBounds.U GaussianGammaHalfPiName.nameF z
  let R := (A*A)*M
  have hM : Γ ⊢[PRAAx] le two M := GaussianNameBounds.U_lower_two _ _
  have large : Γ ⊢[PRAAx] le (num 6) R := by
    have p8 : Γ ⊢[PRAAx] le (two*two*two) R := Common.mul_le_mul (sq_le_sq hA) hM
    exact le_trans (by ipra_le!) p8
  have enough : Γ ⊢[PRAAx] le (num 6) K := by
    let q := GaussianPositiveRationalExponentialDecay.inverseQuery p
    have degree := GaussianPositiveRationalExponentialDecay.degree_in_cutoff (Γ := Γ) two R q
    have reorder : Γ ⊢[PRAAx] GaussianRadiusExponentialName.index (two+R) q ≐ K := by
      change Γ ⊢[PRAAx] GaussianRadiusExponentialName.index (two+R) q ≐
        GaussianRadiusExponentialName.index (R+two) q
      ipra_congr (GaussianRadiusExponentialName.index (var 0) (var 1) : PTm 2)
        with [add_comm two R, .eqRefl q]
    exact le_trans large (le_congr (.eqRefl R) reorder degree)
  ipra_rcases pi_guard (Γ := Γ) t as ⟨hW, hPi⟩
  have h2 := weight_cutoff_guard (Γ := Γ) A z p
  have hU : Γ ⊢[PRAAx] le W U := by
    ipra_le! with [hPi]
  have hD := (envelope A V U W j K hV hW hPi hj h2).andE₁
  have read := (weight_at A V j z p hV).eqTrans (weight_readback A V U W j K hV hW hPi h2)
  have cap := radius_bounded (weightNumerator A V U W j K) (weightDenominator A V U W j K) hD
  have cost := TwistThetaGaussianEnvelope.eleventh_envelope A V U W j K hV hW hU hj enough
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hD (pw_one_le (le_trans Common.one_le_two hA) (num 11))
      (le_congr (mul_comm _ _) (.eqRefl _) cost) cap)

theorem parity_one_inverse_eleventh (A V z p : PTm n)
    (hA : Γ ⊢[PRAAx] le two A) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] bounded (sample A V one z p) (Products.fact (num 6)*pw V (num 11)) (pw A (num 11)) :=
  inverse_eleventh A V one z p hA hV (le_refl _)

#print axioms inverse_eleventh
#print axioms parity_one_inverse_eleventh
#print axioms sample_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGaussianBounds
