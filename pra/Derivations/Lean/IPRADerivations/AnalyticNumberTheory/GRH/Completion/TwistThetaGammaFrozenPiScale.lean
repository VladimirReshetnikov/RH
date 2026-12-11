import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaPiScale
import IPRADerivations.Analysis.Euler.PowerScaling.Named.Parameters.GaussianEulerNamedPowerScalingPowerFrozen
import IPRADerivations.Analysis.Euler.QuadraticSubstitution.Factors.GaussianEulerSquareFactorInverse
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianNamedRadiusExponentialFreeze

/-!
# The actual Mellin scale at a frozen Pi sample

One Pi query fixes the rational Gaussian scale independently of both
output observations. The rate compares the unchanged named Mellin
scale with the original rational inverse factor used in the quadratic
Euler substitution.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaFrozenPiScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_numerator_norm)
open GaussianEulerNamedPowerScalingPowerFrozen (constant_bound multiply_same_denominator unit_rate_after)
open GaussianEulerPositiveScalingConstant (inverseF inverseData inverse_input)
open GaussianEulerSquareFactorInverse (inverseFactorF inverseFactorData)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (exponent query_budget)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (cross_data_congr cross_refl)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianNamedInverseRate (independentRate)
open GaussianNamedMultiplyRate (actual_name_bound)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalMetric (bounded)
open TwistThetaGammaPiLog (piF piCap pi_source logF logData log_input)
open TwistThetaGammaPiScale (exponentF exponentData exponentRadius exponent_input negativeExpF
  negativeExpData scaleF scaleData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev numerator (k : PTm n) : PTm n := GaussianNamedPositiveLogarithm.numerator piF k zero
abbrev denominator (k : PTm n) : PTm n := GaussianNamedPositiveLogarithm.denominator piF k zero

theorem frozen_domain (k : PTm n) : Γ ⊢[PRAAx]
    GaussianPositiveRationalLogarithm.source (numerator k) (denominator k) :=
  (GaussianNamedPositiveLogarithm.decoded_domain piF k zero one piCap pi_source).andE₁

private def commonRadius (R w : PTm n) : PTm n :=
  GaussianNamedRadiusExponentialFreeze.radius (negativeF exponentF) (negativeData (exponentData R w))

def frozenClock (s R w : PTm n) : PTm n :=
  exponent R (exponent (GaussianRadiusExponentialLipschitzRate.factor (commonRadius R w)) s)

private theorem fixed_left_rate (F G : PR 2) (w x y R A D : PTm n)
    (hw : Γ ⊢[PRAAx] bounded w R one) (hD : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] pointCN F x) (hg : Γ ⊢[PRAAx] pointCN G y)
    (h : Γ ⊢[PRAAx] independentRate F G x y A D) : Γ ⊢[PRAAx]
    independentRate (multiplyF constantF F) (multiplyF constantF G)
      (multiplyData constantF F w x) (multiplyData constantF G w y) (R*A) D := by
  have hc := constant_regular (Γ := Γ) w
  have same := GaussianNamedRateRadius.weaken constantF constantF w w zero one zero D
    (le_refl one) hD (le_of_eq_add (d := zero) (by ipra_ring)) (GaussianNamedDifferenceRate.self_rate constantF w hc)
  have raw := multiply_same_denominator constantF F constantF G w x w y zero A D
    (GaussianNameBounds.U F x) R hD hc hf hc hg
    (actual_name_bound F x hf) (constant_bound w R hw) same h
  exact GaussianNamedDifferenceRate.rate_parameters_congr _ _ _ _ _ _ _ _
    (by ipra_ring) (.eqRefl _) raw

private theorem exponent_rate (k z R B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] bounded (ofGaussian z B) R one) : Γ ⊢[PRAAx]
    independentRate (negativeF exponentF) (negativeF GaussianEulerPositiveScalingConstant.exponentF)
      (negativeData (exponentData R (ofGaussian z B)))
      (negativeData (GaussianEulerPositiveScalingConstant.exponentData z B (numerator k) (denominator k)))
      R (unit k) := by
  let w := ofGaussian z B
  let L := GaussianPositiveRationalLogarithm.logF
  let y := GaussianNamedPositiveLogarithm.rationalData piF k zero
  let x := exponentData R w
  let v := GaussianEulerPositiveScalingConstant.exponentData z B (numerator k) (denominator k)
  have hl := log_input.andE₁ (Γ := Γ)
  have hr := GaussianPositiveRationalLogarithm.name_regular _ _ (frozen_domain (Γ := Γ) k)
  have original := GaussianNamedPositiveLogarithm.original_frozen_rate piF k zero one piCap
    (pi_source (Γ := Γ))
  have raw := fixed_left_rate logF L w logData y R one (unit k) hw (unit_positive k) hl hr original
  have h := GaussianNamedDifferenceRate.rate_parameters_congr _ _ _ _ _ _ _ _ (by ipra_ring) (.eqRefl _) raw
  have hx := (exponent_input R w hw).andE₁
  have hv := GaussianEulerPositiveScalingConstant.exponent_regular z B (numerator k) (denominator k)
    (.andI hB (frozen_domain k))
  have aligned := GaussianNamedRateTransport.transport _ _ exponentF GaussianEulerPositiveScalingConstant.exponentF
    _ _ x v R (unit k) (unit_positive k) h
      (GaussianBoundedConstantProductName.ordinary_product_identity logF R w logData (.andI hl hw))
      (cross_refl _ _ hv)
  exact GaussianEulerPowerScalingCompactRate.negative_rate _ _ _ _ _ _ hx hv (unit_positive k) aligned

private theorem inverse_rate (s k z R B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] bounded (ofGaussian z B) R one)
    (hk : Γ ⊢[PRAAx] le (frozenClock s R (ofGaussian z B)) k) : Γ ⊢[PRAAx]
    independentRate negativeExpF inverseF (negativeExpData R (ofGaussian z B))
      (inverseData z B (numerator k) (denominator k)) one (unit s) := by
  let w := ofGaussian z B
  let F := negativeF exponentF
  let G := negativeF GaussianEulerPositiveScalingConstant.exponentF
  let x := negativeData (exponentData R w)
  let y := negativeData (GaussianEulerPositiveScalingConstant.exponentData z B (numerator k) (denominator k))
  let S := commonRadius R w
  let K := GaussianRadiusExponentialLipschitzRate.factor S
  let t := exponent K s
  have left := GaussianExponentialInverse.negative_input exponentF (exponentRadius R)
    (exponentData R w) (exponent_input R w hw)
  have right := inverse_input z B (numerator k) (denominator k) (.andI hB (frozen_domain k))
  have h := unit_rate_after F G x y R k t hk (exponent_rate k z R B hB hw)
  have hl := GaussianNamedRadiusExponentialFreeze.original_input F x left.andE₁
  have hr := GaussianNamedRadiusExponentialFreeze.partner_input F G x y t left.andE₁ right.andE₁ h
  have common := GaussianRadiusExponentialLipschitzRate.independent_rate F G S x y one (unit t)
    (.andI (unit_positive t) (.andI hl (.andI hr h)))
  have moved := GaussianNamedRateTransport.transport _ _ negativeExpF inverseF _ _
    (negativeExpData R w) (inverseData z B (numerator k) (denominator k))
    (K*one) (unit t) (unit_positive t) common
      (GaussianExponentialRadiusIndependence.same_input_cross F (exponentRadius R) S x left hl)
      (GaussianExponentialRadiusIndependence.same_input_cross G _ S y right hr)
  exact GaussianNamedRateRadius.weaken _ _ _ _ _ _ _ _ (unit_positive t) (unit_positive s)
    (le_congr (by ipra_ring) (by ipra_ring) (query_budget K s)) moved

private theorem half_bound : Γ ⊢[PRAAx] bounded (radiusPoint one two) one one := by
  have h₂ := RationalAlgebra.two_positive (Γ := Γ)
  apply GaussianRationalMetric.bounded_of_cleared _ (radiusNumerator one) two one one h₂ (le_refl one)
    (radius_represents one two h₂)
  have norm := congrMul (Prf.eqRefl (one*one)) (radius_numerator_norm (Γ := Γ) one)
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] one ≐ (one*one)*(one*one)).eqTrans norm.eqSymm)
    (by ipra_ring) (Common.one_le_mul _ _ h₂ h₂)

private theorem inverse_exponential_regular (R w : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one) :
    Γ ⊢[PRAAx] pointCN negativeExpF (negativeExpData R w) :=
  GaussianRadiusExponentialName.name_regular (negativeF exponentF) (exponentRadius R)
    (negativeData (exponentData R w)) (GaussianExponentialInverse.negative_input exponentF
      (exponentRadius R) (exponentData R w) (exponent_input R w hw))

theorem scale_regular (R w : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one) :
    Γ ⊢[PRAAx] pointCN scaleF (scaleData R w) :=
  GaussianBoundedConstantProductName.name_regular negativeExpF one (radiusPoint one two)
    (negativeExpData R w) (.andI (inverse_exponential_regular R w hw) half_bound)

/-- Compare the original Mellin scale and the rational inverse factor at independent clocks. -/
theorem original_scale_rate (s k z R B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] bounded (ofGaussian z B) R one)
    (hk : Γ ⊢[PRAAx] le (frozenClock s R (ofGaussian z B)) k) : Γ ⊢[PRAAx]
    independentRate scaleF inverseFactorF (scaleData R (ofGaussian z B))
      (inverseFactorData z B (numerator k) (denominator k)) one (unit s) := by
  let w := ofGaussian z B
  let a : PTm n := radiusPoint one two
  let x := negativeExpData R w
  let y := inverseData z B (numerator k) (denominator k)
  have htwo := RationalAlgebra.two_positive (Γ := Γ)
  have ha : Γ ⊢[PRAAx] bounded a one one := half_bound
  have hl := inverse_exponential_regular R w hw
  have hr := GaussianEulerPositiveScalingConstant.inverse_regular z B (numerator k) (denominator k)
    (.andI hB (frozen_domain k))
  have raw := fixed_left_rate negativeExpF inverseF a x y one one (unit s)
    ha (unit_positive s) hl hr (inverse_rate s k z R B hB hw hk)
  have h := GaussianNamedDifferenceRate.rate_parameters_congr _ _ _ _ _ _ one _
    (by ipra_ring) (.eqRefl _) raw
  have right := GaussianNameArithmetic.multiply_fast constantF inverseF a y (constant_regular a) hr
  have ha₀ : Γ ⊢[PRAAx] GaussianEulerSquareFactorInverse.half ≐ a :=
    GaussianEulerDecayFactorBounds.fraction_is_radius_point one two htwo
  have hy : Γ ⊢[PRAAx] multiplyData constantF inverseF a y ≐
      inverseFactorData z B (numerator k) (denominator k) := by
    unfold inverseFactorData
    ipra_congr (multiplyData constantF inverseF (var 0) (var 1) : PTm 2)
      with [ha₀.eqSymm, Prf.eqRefl y] using [GaussianNameArithmetic.subst_multiplyData]
  exact GaussianNamedRateTransport.transport _ _ scaleF inverseFactorF _ _
    (scaleData R w) (inverseFactorData z B (numerator k) (denominator k)) one (unit s) (unit_positive s) h
      (GaussianBoundedConstantProductName.ordinary_product_identity negativeExpF one a x (.andI hl ha))
      (cross_data_congr _ _ _ _ _ _ hy (.eqRefl _) (cross_refl _ _ right))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaFrozenPiScale

#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaFrozenPiScale.original_scale_rate
