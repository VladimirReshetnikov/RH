import IPRADerivations.Analysis.Euler.CompactExhaustion.GaussianEulerCompactExhaustion
import IPRADerivations.Analysis.Euler.QuadraticSubstitution.GaussianEulerSquareCompactComparison
import IPRADerivations.Analysis.Euler.QuadraticSubstitution.Factors.GaussianEulerSquareFactorCompact
import IPRADerivations.Analysis.Gamma.Integrals.Substitutions.GaussianEulerQuadraticGamma

/-!
# The quadratic Euler integral on an enclosing compact interval

An interval whose quadratic image encloses the Euler cutoff interval
approximates the original whole Gaussian kernel. The caller can choose
the compact time endpoints using ratio bounds on the scale.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerQuadraticEnclosingCompact

open_ipra
open GaussianCoefficientNameBounds (unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianEulerCompactExhaustion (budget denominator original_gamma_rate)
open GaussianEulerQuadraticGamma (productF productData original_kernel_is_inverse_factor_Gamma)
open GaussianEulerQuadraticKernelCompactName (nameF data name_regular)
open GaussianEulerSquareFactorInverse (inverseFactorF inverseFactorData inverse_regular)
open GaussianGammaIntegralCutoffs (etaDen top)
open GaussianGammaReciprocalInverse (gammaF gammaData)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (cross_refl cross_symm)
open GaussianNamedInverseRate (independentRate)
open GaussianNamedMultiplyRate (sampleBound actual_name_bound)
open GaussianRationalQuadratureSquarePartition (lowerNumerator widthNumerator intervalDenominator)
open GaussianEulerSquareTimeGeometry (upperEndpoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (k z R B A c d a C E T : PTm n) : Fm PTm n :=
  GaussianEulerIntegralGammaIdentification.source z R B A ⋏
    (GaussianEulerQuadraticKernelCompactName.source z R B c d a C E T ⋏
      (le one C ⋏ (le (lowerNumerator c a*etaDen k A R) (intervalDenominator d E) ⋏
        le (top k A R*intervalDenominator d E) (lowerNumerator c a+widthNumerator c a C))))

/-- The leading error is the original Euler exhaustion budget times any
proved uniform sample bound for the inverse quadratic scale. -/
theorem original_compact_rate (k z R B A c d a C E T M : PTm n)
    (hs : Γ ⊢[PRAAx] source k z R B A c d a C E T)
    (hM : Γ ⊢[PRAAx] sampleBound inverseFactorF (inverseFactorData z B c d) M) : Γ ⊢[PRAAx]
    independentRate nameF GaussianEulerQuadraticImproperKernel.nameF
      (data z R B c d a C E T) (GaussianEulerQuadraticImproperKernel.data z R B A c d)
      (M*budget A R) (denominator k) := by
  let P := lowerNumerator c a
  let Q := widthNumerator c a C
  let D := intervalDenominator d E
  let S := upperEndpoint c T
  let F := GaussianEulerCompactAdditivity.nameF
  let J := GaussianEulerSquareJacobianCompactName.nameF
  let f := GaussianEulerSquareCompactComparison.imageData z R B a C E T c d
  let j := GaussianEulerSquareJacobianCompactName.data z R B c d a C E T
  let v := inverseFactorData z B c d
  let x := data z R B c d a C E T
  let g := gammaData z R B A
  let u := GaussianEulerQuadraticImproperKernel.data z R B A c d
  have compact := hs.andE₂.andE₁
  have native : Γ ⊢[PRAAx] GaussianEulerQuadraticGamma.source z R B A c d := .andI hs.andE₁ compact.andE₂
  have image := GaussianEulerSquareMappedInterval.original_interval z R B a C E T c d compact
  have sourceImage : Γ ⊢[PRAAx] GaussianEulerPositivePowerChartImageCompactModulus.source z R B P Q D D S :=
    .andI image.andE₁ (.andI (.andI image.andE₂.andE₁ image.andE₁.andE₂.andE₁)
      (.andI (le_congr (Common.mul_one_right D) (.eqRefl _) (mul_le_mul_left D image.andE₂.andE₁))
        (le_congr (.eqRefl _) (mul_comm D S) image.andE₂.andE₂)))
  have enclosed : Γ ⊢[PRAAx] GaussianEulerCompactExhaustion.source z R B A k P Q D D S :=
    .andI hs.andE₁ (.andI sourceImage hs.andE₂.andE₂.andE₂)
  have raw := original_gamma_rate z R B A k P Q D D S enclosed
  have square := GaussianEulerSquareCompactComparison.original_compact_cross z R B a C E T c d
    (.andI compact hs.andE₂.andE₂.andE₁)
  have hg := GaussianEulerIntegralGammaIdentification.original_gamma_regular z R B A hs.andE₁
  have hD := unit_positive (Γ := Γ) (k+num 6)
  have moved := GaussianNamedRateTransport.transport F gammaF J gammaF f g j g (budget A R) (denominator k) hD
    raw (cross_symm _ _ _ _ square) (cross_refl _ _ hg)
  have hc := GaussianEulerQuadraticGamma.constant_source z R B A c d native
  have hj := GaussianEulerSquareJacobianCompactName.name_regular z R B c d a C E T compact
  have hx := name_regular z R B c d a C E T compact
  have hi := inverse_regular z B c d hc
  have scaled := GaussianNamedMultiplyRate.independent_rate inverseFactorF J inverseFactorF gammaF v j v g
    zero one (budget A R) (denominator k) (GaussianNameBounds.U J j) M (le_refl one) hD
    hi hj hi hg (actual_name_bound J j hj) hM (GaussianNamedDifferenceRate.self_rate _ _ hi) moved
  have rate := GaussianNamedDifferenceRate.rate_parameters_congr _ _ _ _ _ _ (M*budget A R) (denominator k)
    (by unfold GaussianNamedMultiplyRate.leadingNumerator; ipra_ring)
    (by unfold GaussianNamedMultiplyRate.leadingDenominator; ipra_ring) scaled
  have cancel := GaussianEulerSquareFactorInverse.cancel J nameF j x z B c d hc hj hx
    (GaussianEulerSquareFactorCompact.original_compact_cross z R B c d a C E T compact)
  exact GaussianNamedRateTransport.transport _ productF nameF GaussianEulerQuadraticImproperKernel.nameF
    _ (productData z R B A c d) x u (M*budget A R) (denominator k) hD rate cancel
    (original_kernel_is_inverse_factor_Gamma z R B A c d native)

#print axioms original_compact_rate

end LeanProofs.IPRA.Analysis.GaussianEulerQuadraticEnclosingCompact
