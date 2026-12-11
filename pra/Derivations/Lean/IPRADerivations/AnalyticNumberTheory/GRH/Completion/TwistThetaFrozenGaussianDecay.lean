import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianShiftIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPiFrozenArgument
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds

/-! The original Gaussian exponential equals the rational decay
computed from an independently chosen π observation, with explicit rate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenGaussianDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianInverseBinomialRows (negative_product negative_congr)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianNamedInverseRate (rate_at rateNumerator rateDenominator)
open GaussianPiRationalScale (point point_bound point_negate)
open GaussianRadiusExponentialName (sample input bounded_samples_at)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaGaussianShiftIdentity (signedExpF signedExpData signed_input weight_signed)
open TwistThetaOriginalGaussian (weightF weightData)
open TwistThetaPiFrozenArgument (frozen frozen_readback frozen_input frozen_exponential_rate scaleF scaleRadius scaledData scaled_input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem frozen_argument (h a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] frozen h (point true a b) ≐ decayPoint (piNumerator h*a) (piDenominator h*b) := by
  let H := piNumerator h
  let K := piDenominator h
  have hK := (pi_guard (Γ := Γ) h).andE₁
  have hD := positive_product (Γ := Γ) K b hK hb
  have negative : Γ ⊢[PRAAx] point true a b ≐ GaussianRationalMetric.qnegative (radiusPoint a b) :=
    (point_negate false a b hb).eqSymm
  let left := radiusPoint a b
  let right := radiusPoint H K
  let target := GaussianPositiveRationalLogarithm.fraction (H*a) (K*b)
  have read := (frozen_readback (Γ := Γ) h (point true a b)).eqTrans
    (qmul_congr negative (.eqRefl right))
  have evaluated : Γ ⊢[PRAAx] GaussianRationalHorner.qmul left right ≐ target :=
    (qmul_commutative left right).eqTrans
      ((radius_multiply H K a b hK hb).eqTrans (fraction_is_radius_point (H*a) (K*b) hD).eqSymm)
  have result := ((negative_product (Γ := Γ) left right).eqSymm).eqTrans (negative_congr evaluated)
  exact read.eqTrans result

/-- One precision for the frozen π and another for Gaussian samples,
with a coefficient depending only on the prescribed argument cap. -/
theorem signed_at_frozen (p h a b x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let R := scaleRadius a x
    Γ ⊢[PRAAx] distanceBounded (ap2 signedExpF p (signedExpData true a b x))
      (ap2 decayF p (decayData (piNumerator h*a) (piDenominator h*b)))
      (factor R*a*unit p+num 6*unit h) (unit h*unit p) := by
  intro R
  let H := unit h
  let U := unit p
  let D := factor R*a
  let z := point true a b
  let X := scaledData a z x
  let w := frozen h z
  let v := decayPoint (piNumerator h*a) (piDenominator h*b)
  let S := GaussianNameBounds.U constantF v
  have hH := unit_positive (Γ := Γ) h
  have hU := unit_positive (Γ := Γ) p
  have hHU := positive_product (Γ := Γ) H U hH hU
  have room : Γ ⊢[PRAAx] le (one*a) (a*b) :=
    le_congr (mul_comm a one) (.eqRefl _) (mul_le_mul_left a hb)
  have zBound := point_bound true a b a one hb (le_refl one) room
  have left := GaussianArctangentExponentialPeriod.same_exp_different_radius_at scaleF
    (TwistThetaGaussianShiftIdentity.radius a x) R X p (signed_input true a b x hb) (scaled_input a z x zBound)
  have middleRaw := rate_at (GaussianRadiusExponentialName.nameF scaleF) (GaussianRadiusExponentialName.nameF constantF)
    (GaussianRadiusExponentialName.data R X) (GaussianRadiusExponentialName.data R w) D H p p
    (frozen_exponential_rate a z x h zBound)
  have middle := distance_radius_mono _ _ _ (rateDenominator H p p) (D*U+two*H) (H*U)
    (GaussianNamedInverseRate.denominator_positive H p p hH) hHU
    (le_of_eq_add (d := zero) (by unfold rateNumerator rateDenominator U; ipra_ring)) middleRaw
  have read : Γ ⊢[PRAAx] w ≐ v := frozen_argument h a b hb
  have inputAt : Γ ⊢[PRAAx] input constantF R v := by
    have value := bounded_samples_at constantF R w zero (frozen_input a z x h zBound).andE₂
    exact GaussianSignedNameExponentialOrder.constant_input v R
      (GaussianRationalReciprocal.bound_congr ((constant_at zero w).eqTrans read) (.eqRefl _) (.eqRefl _) value)
  have sameSample : Γ ⊢[PRAAx] sample constantF R p w ≐ sample constantF R p v := by
    ipra_congr (sample constantF (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl R, .eqRefl p, read] using [sample]
  have right := distance_congr sameSample.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianArctangentExponentialPeriod.same_exp_different_radius_at constantF R S v p inputAt
      (GaussianGammaFiniteApproximantName.exponential_input constantF v (constant_regular v)))
  have l := distance_radius_scale hU hH left
  have r := distance_radius_scale hU hH right
  have first := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm U H) l
  have last := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm U H) r
  have joined := distance_triangle_same _ _ _ _ _ _ hHU
    (distance_triangle_same _ _ _ _ _ _ hHU first middle) last
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold D U H; ipra_ring) (.eqRefl _) joined

/-- The original reciprocal Gaussian with argument A/B can be replaced
by its rational frozen-π decay at the same observation clock. -/
theorem original_at_frozen (p h A B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    let R := scaleRadius (A*A) x
    Γ ⊢[PRAAx] distanceBounded (ap2 weightF p (weightData A B x))
      (ap2 decayF p (decayData (piNumerator h*(A*A)) (piDenominator h*(B*B))))
      (factor R*(A*A)*unit p+num 8*unit h) (unit h*unit p) := by
  intro R
  have hH := unit_positive (Γ := Γ) h
  have hU := unit_positive (Γ := Γ) p
  have first := cross_diagonal_at p (weight_signed A B x hB)
  have scaled := distance_radius_scale hU hH first
  have aligned := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm (unit p) (unit h)) scaled
  have second := signed_at_frozen p h (A*A) (B*B) x (positive_product _ _ hB hB)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hH hU) aligned second)

#print axioms signed_at_frozen
#print axioms original_at_frozen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenGaussianDecay
