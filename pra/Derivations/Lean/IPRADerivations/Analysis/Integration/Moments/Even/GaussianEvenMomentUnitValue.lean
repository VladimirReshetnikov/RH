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
  let g := GaussianPositiveRationalLogarithm.negativeF
  let y := GaussianGammaEulerShift.negativeLogData (one : PTm n)
  let a := (one : PTm n)
  have hf := GaussianGammaFiniteApproximantName.log_regular (Γ := Γ) a (le_refl a)
  have hg := GaussianGammaEulerShift.negative_log_regular (Γ := Γ) a (le_refl a)
  have hn := GaussianMeshLogSign.original_log_negation (Γ := Γ) a (le_refl a)
  have align := add_equivalent f f g (negativeF f) a a y (GaussianNameRingLaws.negativeData a)
    hf hf hg (negative_fast f a hf) (cross_to_diagonal _ _ _ _ (cross_refl f a hf))
    (cross_to_diagonal _ _ _ _ hn)
  exact cross_trans _ _ _ _ _ _ align (GaussianNameRingLaws.add_negative f a hf)

theorem inverse_scaling_unit (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent inverseF oneF (inverseData z B one one) one := by
  let x := exponentData z B one one
  let R := radius z B one one
  let g := GaussianPositiveRationalLogarithm.logF
  let y := GaussianPositiveRationalLogarithm.data (one : PTm n) one
  let a := ofGaussian z B
  have pos : Γ ⊢[PRAAx] GaussianEulerPositiveScalingConstant.source B one one :=
    .andI hB (.andI (le_refl one) (le_refl one))
  have ha := constant_regular (Γ := Γ) a
  have hg := GaussianPositiveRationalLogarithm.name_regular (Γ := Γ) one one pos.andE₂
  have replace := GaussianGammaAdjacentCutoff.multiply_cross constantF constantF g zeroF a a y one
    ha ha hg (zero_fast one) (cross_refl _ _ ha) unit_rational_logarithm
  have eq : Γ ⊢[PRAAx] crossEquivalent exponentF zeroF x one :=
    cross_trans _ _ _ _ _ _ replace (GaussianNameRingLaws.multiply_zero_right constantF a one one)
  have h := GaussianEulerPositiveScalingConstant.original_input z B one one pos
  have expEq := GaussianRadiusExponentialName.cross_proper exponentF zeroF R x one h
    (GaussianExponentialInverse.zero_input R one) eq
  exact GaussianNamedExponentialDifferenceIdentity.negative_exponential_of_one exponentF R x one h
    (cross_trans _ _ _ _ _ _ expEq (GaussianExponentialInverse.zero_exponential_cross R one))

/-- At Gaussian scaling one, the whole-line moment contains only the
literal factorial coefficient and the independently named square root. -/
theorem unit_whole_moment (j x : PTm n) : Γ ⊢[PRAAx]
    crossEquivalent GaussianEvenMomentWholeLine.nameF GaussianGammaHalfSqrtValues.valueF
      (GaussianEvenMomentWholeLine.data j one one) (GaussianGammaHalfSqrtValues.valueData j x) := by
  let a := argument j
  let A := inverseData a two one one
  let B := GaussianGammaHalfSqrtValues.valueData j x
  let v := GaussianGammaHalfSqrtValues.valueF
  have base := GaussianEvenMomentWholeLineValue.original_whole_value (Γ := Γ) j one one x (le_refl one) (le_refl one)
  have htwo : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have inv := GaussianEulerPositiveScalingConstant.inverse_regular a two one one (.andI htwo (.andI (le_refl one) (le_refl one)))
  have fac := multiply_fast (Γ := Γ) constantF GaussianGammaHalfSqrtValues.sqrtF (factorialValue j) x
    (constant_regular (factorialValue j)) (GaussianGammaHalfSqrtValues.sqrt_regular x)
  have remove := GaussianNameRingLaws.multiply_unit_left inverseF v A B one inv fac (inverse_scaling_unit a two htwo)
  exact cross_trans _ _ _ _ _ _ base remove

#print axioms unit_whole_moment

end LeanProofs.IPRA.Analysis.GaussianEvenMomentUnitValue
