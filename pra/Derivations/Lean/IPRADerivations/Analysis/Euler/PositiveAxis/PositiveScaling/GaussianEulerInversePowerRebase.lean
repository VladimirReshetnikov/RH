import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerInverseRationalPowerOrder
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerInversePowerProduct
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmPower

/-! Move the exponent numerator into the rational time and combine inverse roots. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerInversePowerRebase

open_ipra
open GaussianEulerPositiveScalingConstant (source exponentF exponentData radius inverseF inverseData inverse_input)
open GaussianEulerInverseRationalPowerOrder (order_of_cleared)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_multiply radius_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRationalLogarithm (logF)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNamedPositiveExponentialOrder (realOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coefficient_product (e f : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] qmul (radiusPoint one f) (naturalPoint e) ≐ radiusPoint e f :=
  (qmul_congr (.eqRefl _) (GaussianEulerDecayFactorBounds.fraction_is_radius_point e one (le_refl one))).eqTrans
    ((radius_multiply one f e one hf (le_refl one)).eqTrans (radius_congr (one_mul _) (Common.mul_one_right _)))

private theorem rebase_exponent (e f a b : PTm n) (h : Γ ⊢[PRAAx] source f a b) :
    Γ ⊢[PRAAx] crossEquivalent exponentF exponentF (exponentData (radiusNumerator e) f a b)
      (exponentData (radiusNumerator one) f (pw a e) (pw b e)) := by
  let X := GaussianPositiveRationalLogarithm.data a b
  let Y := GaussianPositiveRationalLogarithm.data (pw a e) (pw b e)
  have positiveBase := GaussianHarmonicLogarithmPower.power_source a b e h.andE₂
  have row := GaussianHarmonicIntegerExponential.row_source a b h.andE₂.andE₁ h.andE₂.andE₂
  have logs := cross_trans _ _ _ _ _ _
    (GaussianHarmonicLogarithmPower.original_logarithm_power a b e h.andE₂)
    (GaussianHarmonicIntegerExponential.scaled_to_original_exponent e a b b a row)
  have coefficient := cross_trans _ _ _ _ _ _
    (NameTactics.constant_mul_cross (radiusPoint one f) (naturalPoint e))
    (NameTactics.constant_eq_cross (coefficient_product e f h.andE₁))
  change Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF logF) (multiplyF constantF logF)
    (multiplyData constantF logF (radiusPoint e f) X) (multiplyData constantF logF (radiusPoint one f) Y)
  ipra_name_ring with [logs, coefficient, constant_regular (Γ := Γ) (radiusPoint e f),
    constant_regular (Γ := Γ) (radiusPoint one f), constant_regular (Γ := Γ) (naturalPoint e),
    GaussianPositiveRationalLogarithm.name_regular a b h.andE₂,
    GaussianPositiveRationalLogarithm.name_regular (pw a e) (pw b e) positiveBase]
    using [GaussianHarmonicIntegerExponential.originalExponentF,
      GaussianHarmonicIntegerExponential.originalExponentData, GaussianNaturalScaleProductName.productF,
      GaussianNaturalScaleProductName.productData]

/-- The original inverse power at exponent e/f equals the original inverse
f-th root at the exact rational time (a/b)^e. -/
theorem inverse_power_rebase (e f a b : PTm n) (h : Γ ⊢[PRAAx] source f a b) :
    Γ ⊢[PRAAx] crossEquivalent inverseF inverseF (inverseData (radiusNumerator e) f a b)
      (inverseData (radiusNumerator one) f (pw a e) (pw b e)) := by
  have positiveBase := GaussianHarmonicLogarithmPower.power_source a b e h.andE₂
  exact GaussianExponentialRadiusIndependence.independent_radii_proper _ _ _ _ _ _
    (inverse_input _ _ _ _ h) (inverse_input _ _ _ _ (.andI h.andE₁ positiveBase))
    (NameTactics.negative_cross (rebase_exponent e f a b h))

/-- The product of two original inverse powers with common exponent
denominator is a single original inverse root at the product of the two
powered rational times. -/
theorem inverse_power_product_rebase (e j f a b c d : PTm n)
    (h₁ : Γ ⊢[PRAAx] source f a b) (h₂ : Γ ⊢[PRAAx] source f c d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF inverseF inverseF) inverseF
      (multiplyData inverseF inverseF (inverseData (radiusNumerator e) f a b) (inverseData (radiusNumerator j) f c d))
      (inverseData (radiusNumerator one) f (pw a e*pw c j) (pw b e*pw d j)) := by
  have product := GaussianEulerInversePowerProduct.original_inverse_product (radiusNumerator one) f
    (pw a e) (pw b e) (pw c j) (pw d j) <| .andI h₁.andE₁
      (.andI (GaussianHarmonicLogarithmPower.power_source a b e h₁.andE₂)
        (GaussianHarmonicLogarithmPower.power_source c d j h₂.andE₂))
  exact cross_trans _ _ _ _ _ _
    (NameTactics.multiply_cross (inverse_power_rebase e f a b h₁) (inverse_power_rebase j f c d h₂))
    (cross_symm _ _ _ _ product)

/-- A cleared rational comparison gives order against the two original
inverse powers, with independent observation allowances. -/
theorem order_of_product_cleared (A B e j f a b c d : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h₁ : Γ ⊢[PRAAx] source f a b) (h₂ : Γ ⊢[PRAAx] source f c d)
    (clear : Γ ⊢[PRAAx] le (pw A f*(pw a e*pw c j)) (pw B f*(pw b e*pw d j))) :
    Γ ⊢[PRAAx] realOrder constantF (multiplyF inverseF inverseF) (radiusPoint A B)
      (multiplyData inverseF inverseF (inverseData (radiusNumerator e) f a b) (inverseData (radiusNumerator j) f c d)) := by
  let u := pw a e*pw c j
  let v := pw b e*pw d j
  have sources := GaussianHarmonicLogarithmProduct.product_source (pw a e) (pw b e) (pw c j) (pw d j)
    (.andI (GaussianHarmonicLogarithmPower.power_source a b e h₁.andE₂)
      (GaussianHarmonicLogarithmPower.power_source c d j h₂.andE₂))
  have single := order_of_cleared A B one f u v hB (.andI h₁.andE₁ sources)
    (le_congr (congrMul (.eqRefl _) (pw_one u).eqSymm) (congrMul (.eqRefl _) (pw_one v).eqSymm) clear)
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (cross_refl constantF _ (constant_regular _))
    (cross_symm _ _ _ _ (inverse_power_product_rebase e j f a b c d h₁ h₂)) single

#print axioms inverse_power_product_rebase
#print axioms order_of_product_cleared

end LeanProofs.IPRA.Analysis.GaussianEulerInversePowerRebase
