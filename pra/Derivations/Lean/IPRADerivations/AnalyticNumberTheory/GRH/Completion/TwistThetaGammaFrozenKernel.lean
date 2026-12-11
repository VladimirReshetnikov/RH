import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaFrozenPiScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaStripChart
import IPRADerivations.Analysis.Gamma.Integrals.Substitutions.GaussianEulerQuadraticGamma

/-!
# The native Mellin factor from the actual quadratic kernel

The original improper kernel at a fixed sample of Pi approximates the
actual product of the named Pi scale and Gamma. The fixed sample is
chosen before either output observation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaFrozenKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerNamedPowerScalingPowerFrozen (multiply_same_denominator)
open GaussianEulerQuadraticGamma (productF productData)
open GaussianEulerQuadraticImproperKernel (nameF data sample name_at)
open GaussianEulerSquareFactorInverse (inverseFactorF inverseFactorData inverse_regular)
open GaussianFastValueCut (exponent query_budget)
open GaussianGammaReciprocalInverse (gammaF gammaData)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus)
open GaussianNameBounds (U)
open GaussianNameEquivalence (cross_refl)
open GaussianNamedInverseRate (independentRate rate_at rateNumerator rateDenominator denominator_positive)
open GaussianNamedMultiplyRate (actual_name_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (ofGaussian qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open TwistThetaGammaFrozenPiScale (numerator denominator)
open TwistThetaGammaPiScale (scaleF scaleData scaleSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev factorF : PR 2 := multiplyF scaleF gammaF
def factorData (z R B A : PTm n) : PTm n :=
  multiplyData scaleF gammaF (scaleData R (ofGaussian z B)) (gammaData z R B A)

def frozenClock (s z R B A : PTm n) : PTm n :=
  TwistThetaGammaFrozenPiScale.frozenClock (exponent (U gammaF (gammaData z R B A)) s) R (ofGaussian z B)

private theorem chart_bound (z R B A : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source z R B A) :
    Γ ⊢[PRAAx] bounded (ofGaussian z B) R one := by
  have hB := hs.andE₁.andE₂.andE₁.andE₁
  apply GaussianRationalMetric.bounded_of_cleared _ z B R one hB (le_refl one)
    (GaussianRationalHorner.ofGaussian_represents z B hB)
  exact le_congr (by ipra_ring) (by ipra_ring) hs.andE₁.andE₂.andE₁.andE₂

private theorem kernel_source (k z R B A : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source z R B A) :
    Γ ⊢[PRAAx] GaussianEulerQuadraticGamma.source z R B A (numerator k) (denominator k) :=
  .andI hs (TwistThetaGammaFrozenPiScale.frozen_domain k)

/-- Compare the unchanged native Gamma product with the genuine quadratic integral. -/
theorem original_kernel_rate (s k z R B A : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source z R B A)
    (hk : Γ ⊢[PRAAx] le (frozenClock s z R B A) k) : Γ ⊢[PRAAx]
    independentRate factorF nameF (factorData z R B A) (data z R B A (numerator k) (denominator k))
      one (unit s) := by
  let c := numerator k
  let d := denominator k
  let w := ofGaussian z B
  let x := scaleData R w
  let y := gammaData z R B A
  let u := inverseFactorData z B c d
  let M := U gammaF y
  let t := exponent M s
  have source := kernel_source k z R B A hs
  have hw := chart_bound z R B A hs
  have gx := GaussianEulerIntegralGammaIdentification.original_gamma_regular z R B A hs
  have inverseSource := GaussianEulerQuadraticGamma.constant_source z R B A c d source
  have gu := inverse_regular z B c d inverseSource
  have scaleRate := TwistThetaGammaFrozenPiScale.original_scale_rate t k z R B inverseSource.andE₁ hw hk
  have gf := TwistThetaGammaFrozenPiScale.scale_regular R w hw
  have same := GaussianNamedRateRadius.weaken gammaF gammaF y y zero one zero (unit t)
    (le_refl one) (unit_positive t) (le_of_eq_add (d := zero) (by ipra_ring))
    (GaussianNamedDifferenceRate.self_rate gammaF y gx)
  have raw := multiply_same_denominator scaleF gammaF inverseFactorF gammaF x y u y one zero (unit t)
    M (U inverseFactorF u) (unit_positive t) gf gx gu gx
    (actual_name_bound gammaF y gx) (actual_name_bound inverseFactorF u gu) scaleRate same
  have reduced := GaussianNamedRateRadius.weaken _ _ _ _ _ _ one (unit s)
    (unit_positive t) (unit_positive s) (le_congr (by ipra_ring) (by ipra_ring) (query_budget M s)) raw
  exact GaussianNamedRateTransport.transport factorF productF factorF nameF _ _
    (factorData z R B A) (data z R B A c d) one (unit s) (unit_positive s) reduced
    (cross_refl _ _ (GaussianNameArithmetic.multiply_fast scaleF gammaF x y gf gx))
    (GaussianEulerQuadraticGamma.original_kernel_is_inverse_factor_Gamma z R B A c d source)

def sampleError (z R B A : PTm n) : PTm n :=
  multiplyModulus scaleF gammaF (scaleData R (ofGaussian z B)) (gammaData z R B A)+num 4

/-- Read both literal samples in the factor floor and the cofinal Gaussian quadrature. -/
theorem original_kernel_sample_distance (s k z R B A : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source z R B A)
    (hk : Γ ⊢[PRAAx] le (frozenClock s z R B A) k) : Γ ⊢[PRAAx]
    distanceBounded (qmul (TwistThetaGammaFloor.gammaSample z R B A s) (scaleSample R (ofGaussian z B) s))
      (sample s z R B A (numerator k) (denominator k)) (sampleError z R B A) (unit s) := by
  let w := ofGaussian z B
  let x := scaleData R w
  let y := gammaData z R B A
  let X := ap2 factorF s (factorData z R B A)
  let u := ap2 scaleF s x
  let v := ap2 gammaF s y
  let p := ap2 nameF s (data z R B A (numerator k) (denominator k))
  let M := multiplyModulus scaleF gammaF x y
  have h := unit_positive (Γ := Γ) s
  have gx := GaussianEulerIntegralGammaIdentification.original_gamma_regular z R B A hs
  have gf := TwistThetaGammaFrozenPiScale.scale_regular R w (chart_bound z R B A hs)
  have product := GaussianNameRingLaws.multiply_sample_error scaleF gammaF x y s gf gx
  have comparison := rate_at factorF nameF _ _ one (unit s) s s
    (original_kernel_rate s k z R B A hs hk)
  have near : Γ ⊢[PRAAx] distanceBounded X p (num 3) (unit s) :=
    distance_radius_mono _ _ _ _ _ _ (denominator_positive (unit s) s s h) h
      (le_of_eq_add (d := zero) (by unfold rateNumerator rateDenominator; ipra_ring)) comparison
  have chain := distance_triangle_same (qmul u v) X p (M+one) (num 3) (unit s) h
    (distance_symmetric _ _ _ _ h product) near
  exact distance_congr (qmul_commutative u v) (name_at s z R B A (numerator k) (denominator k))
    (by unfold sampleError M x y; ipra_ring) (.eqRefl _) chain

/-- At a rational point in the strip, the kernel exponent is `(s+e)/2`. -/
theorem strip_source (h A D e : PTm n) (B : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (LeanProofs.IPRA.Foundations.GapDecision.zabs B) (h*D))
    (he : Γ ⊢[PRAAx] le e one) : Γ ⊢[PRAAx]
    GaussianEulerIntegralGammaIdentification.source (TwistThetaGammaStripChart.numerator A D e B)
      (TwistThetaGammaStripChart.radius h) (TwistThetaGammaStripChart.denominator D) (num 4) := by
  let z := TwistThetaGammaStripChart.numerator A D e B
  let E := TwistThetaGammaStripChart.denominator D
  let X := TwistThetaGammaStripChart.realNumerator A D e
  have native := (TwistThetaGammaStripChart.gamma_source h A D e B hD hA hB he).andE₁
  have gap : Γ ⊢[PRAAx] le E (num 4*X) := by
    unfold E X TwistThetaGammaStripChart.denominator TwistThetaGammaStripChart.realNumerator
    ipra_le!
  have margin : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.realLower z (num 4) E := by
    unfold GaussianEulerLowerPowerCoefficients.realLower
    apply zle_of_toZ (monus (num 4*X) E)
    have paid := natEq (eq_add_of_le gap)
    unfold z TwistThetaGammaStripChart.numerator
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, ComplexLogarithmRemainder.eval_re_code]
    ipra_simps
    exact paid.symm
  exact .andI (.andI (by ipra_pos) (.andI native.andE₂ margin)) native.andE₁

#print axioms original_kernel_rate
#print axioms original_kernel_sample_distance
#print axioms strip_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaFrozenKernel
