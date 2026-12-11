import IPRADerivations.Analysis.Euler.PositiveAxis.GaussianEulerPositiveTimePowerProduct
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerPositiveScalingConstant
import IPRADerivations.Core.CongruenceTactic

/-! Products of the original inverse power names at positive rational times. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerInversePowerProduct

open_ipra
open GaussianBoundedInverseApartness (ones_equivalent reciprocal_matches_inverse)
open GaussianEulerPositiveScalingConstant (nameF data shifted_power_data name_regular inverseF inverseData
  inverse_regular inverse_product original_reciprocal_input original_reciprocal_is_inverse anchor)
open GaussianEulerPositiveTimePowerProduct (source original_power_product)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaReciprocalInverse (inverse_pairs)
open GaussianNameArithmetic (multiplyF multiplyData subst_multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl cross_symm cross_trans cross_at)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev productF : PR 2 := multiplyF inverseF inverseF

def productData (z B a b c d : PTm n) : PTm n :=
  multiplyData inverseF inverseF (inverseData z B a b) (inverseData z B c d)

ipra_subst productData

private theorem positive_product (z B a b c d : PTm n) (hs : Γ ⊢[PRAAx] source B a b c d) :
    Γ ⊢[PRAAx] crossEquivalent nameF (multiplyF nameF nameF)
      (data z B (a*c) (b*d)) (multiplyData nameF nameF (data z B a b) (data z B c d)) := by
  have hx := shifted_power_data z B a b hs.andE₁
  have hy := shifted_power_data z B c d hs.andE₁
  have hxy := shifted_power_data z B (a*c) (b*d) hs.andE₁
  refine cross_data_congr _ _ _ _ _ _ hxy ?_ (original_power_product (shifted z B) B a b c d hs)
  change Γ ⊢[PRAAx] multiplyData nameF nameF
    (GaussianEulerIntegrandName.powerData (shifted z B) B a b)
    (GaussianEulerIntegrandName.powerData (shifted z B) B c d) ≐
      multiplyData nameF nameF (data z B a b) (data z B c d)
  ipra_congr (multiplyData nameF nameF (var 0) (var 1) : PTm 2) with [hx, hy] using [subst_multiplyData]

/-- On the original names the inverse power of a product equals the product
of its inverse powers, with the clocks of all three programs intact. -/
theorem original_inverse_product (z B a b c d : PTm n) (hs : Γ ⊢[PRAAx] source B a b c d) :
    Γ ⊢[PRAAx] crossEquivalent inverseF productF (inverseData z B (a*c) (b*d)) (productData z B a b c d) := by
  let xy := data z B (a*c) (b*d)
  let inv := productData z B a b c d
  have left := Prf.andI hs.andE₁ hs.andE₂.andE₁
  have right := Prf.andI hs.andE₁ hs.andE₂.andE₂
  have both := Prf.andI hs.andE₁ (GaussianHarmonicLogarithmProduct.product_source a b c d hs.andE₂)
  have hx := name_regular z B a b left
  have hy := name_regular z B c d right
  have hxy := name_regular z B (a*c) (b*d) both
  have hi := inverse_regular z B a b left
  have hj := inverse_regular z B c d right
  have invReg := multiply_fast inverseF inverseF _ _ hi hj
  have posReg := multiply_fast nameF nameF _ _ hx hy
  have invPair := inverse_pairs nameF nameF inverseF inverseF _ _ _ _ xy hx hy hi hj
    (cross_trans _ _ _ _ _ _ (inverse_product z B a b left) (ones_equivalent _ _))
    (cross_trans _ _ _ _ _ _ (inverse_product z B c d right) (ones_equivalent _ _))
  have move := multiply_cross nameF (multiplyF nameF nameF) productF productF xy _ inv inv
    hxy posReg invReg invReg (positive_product z B a b c d hs) (cross_refl productF inv invReg)
  have inverseIdentity := cross_trans _ _ _ _ _ _ move invPair
  have native := reciprocal_matches_inverse nameF productF (anchor z B (a*c) (b*d)) xy inv
    hxy invReg (original_reciprocal_input z B (a*c) (b*d) both).andE₂ inverseIdentity
  exact cross_trans _ _ _ _ _ _
    (cross_symm _ _ _ _ (original_reciprocal_is_inverse z B (a*c) (b*d) both)) native

theorem original_observations (p q z B a b c d : PTm n) (hs : Γ ⊢[PRAAx] source B a b c d) :
    Γ ⊢[PRAAx] distanceBounded (ap2 inverseF p (inverseData z B (a*c) (b*d)))
      (ap2 productF q (productData z B a b c d)) (unit p+unit q) (unit p*unit q) :=
  cross_at _ _ _ _ p q (original_inverse_product z B a b c d hs)

#print axioms original_inverse_product
#print axioms original_observations

end LeanProofs.IPRA.Analysis.GaussianEulerInversePowerProduct
