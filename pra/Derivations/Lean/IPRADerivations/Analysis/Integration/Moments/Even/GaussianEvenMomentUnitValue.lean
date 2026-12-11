import IPRADerivations.Analysis.Integration.Moments.Even.GaussianEvenMomentWholeLineValue
import IPRADerivations.Analysis.Exponential.Names.Derivatives.GaussianNamedExponentialDifferenceIdentity
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.GaussianMeshLogSign

/-! The unit Gaussian even moments are the factorial multiplier times
sqrt π. The named scaling factor at the rational point one cancels. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEvenMomentUnitValue

open_ipra
open GaussianEulerPositiveScalingConstant (exponentF exponentData radius inverseF inverseData)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaHalfIntegerDomain (argument)
open GaussianGammaHalfRisingFactorial (factorialValue)
open GaussianNameArithmetic (add_equivalent multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_refl cross_trans)
open GaussianNameRingLaws (zeroF zero_fast negativeF negative_fast oneF one_fast)
open GaussianRationalHorner (ofGaussian)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_rational_logarithm : Γ ⊢[PRAAx]
    crossEquivalent GaussianPositiveRationalLogarithm.logF zeroF (GaussianPositiveRationalLogarithm.data one one) one := by
  let f := GaussianPositiveRationalLogarithm.baseF
  have hf := GaussianGammaFiniteApproximantName.log_regular (Γ := Γ) one (le_refl one)
  exact cross_trans _ _ _ _ _ _
    (add_equivalent f f _ (negativeF f) one one _ (GaussianNameRingLaws.negativeData one)
      hf hf (GaussianGammaEulerShift.negative_log_regular one (le_refl one)) (negative_fast f one hf)
      (cross_to_diagonal _ _ _ _ (cross_refl f one hf))
      (cross_to_diagonal _ _ _ _ (GaussianMeshLogSign.original_log_negation one (le_refl one))))
    (GaussianNameRingLaws.add_negative f one hf)

theorem inverse_scaling_unit (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent inverseF oneF (inverseData z B one one) one := by
  let x := exponentData z B one one
  let R := radius z B one one
  let a := ofGaussian z B
  have pos : Γ ⊢[PRAAx] GaussianEulerPositiveScalingConstant.source B one one :=
    .andI hB (.andI (le_refl one) (le_refl one))
  have ha := constant_regular (Γ := Γ) a
  have h := GaussianEulerPositiveScalingConstant.original_input z B one one pos
  exact GaussianNamedExponentialDifferenceIdentity.negative_exponential_of_one exponentF R x one h
    (cross_trans _ _ _ _ _ _
      (GaussianRadiusExponentialName.cross_proper exponentF zeroF R x one h
        (GaussianExponentialInverse.zero_input R one)
        (cross_trans _ _ _ _ _ _
          (GaussianGammaAdjacentCutoff.multiply_cross constantF constantF _ zeroF a a _ one
            ha ha (GaussianPositiveRationalLogarithm.name_regular one one pos.andE₂) (zero_fast one)
            (cross_refl _ _ ha) unit_rational_logarithm)
          (GaussianNameRingLaws.multiply_zero_right constantF a one one)))
      (GaussianExponentialInverse.zero_exponential_cross R one))

/-- At Gaussian scaling one, the whole-line moment contains only the
literal factorial coefficient and the independently named square root. -/
theorem unit_whole_moment (j x : PTm n) : Γ ⊢[PRAAx]
    crossEquivalent GaussianEvenMomentWholeLine.nameF GaussianGammaHalfSqrtValues.valueF
      (GaussianEvenMomentWholeLine.data j one one) (GaussianGammaHalfSqrtValues.valueData j x) :=
  cross_trans _ _ _ _ _ _
    (GaussianEvenMomentWholeLineValue.original_whole_value j one one x (le_refl one) (le_refl one))
    (GaussianNameRingLaws.multiply_unit_left inverseF _ _ _ one
      (GaussianEulerPositiveScalingConstant.inverse_regular (argument j) two one one
        (.andI Common.one_le_two (.andI (le_refl one) (le_refl one))))
      (multiply_fast constantF GaussianGammaHalfSqrtValues.sqrtF (factorialValue j) x
        (constant_regular (factorialValue j)) (GaussianGammaHalfSqrtValues.sqrt_regular x))
      (inverse_scaling_unit (argument j) two Common.one_le_two))

#print axioms unit_whole_moment

end LeanProofs.IPRA.Analysis.GaussianEvenMomentUnitValue
