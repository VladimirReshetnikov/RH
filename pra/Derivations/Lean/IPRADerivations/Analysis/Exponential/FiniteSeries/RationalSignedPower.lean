import IPRADerivations.Analysis.Exponential.FiniteSeries.FiniteExponential
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! # Signed powers as canonical rational numbers -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.FiniteExponential

open_ipra
open LogarithmExponentialCoefficients (value)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalArithmetic (multiply multiply_guard)
open RationalNormalForm (normalize_well_formed)
open GaussianRationalSyntheticBounds (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized_power_zero (x : PTm n) :
    Γ ⊢[PRAAx] normalize (power x zero) one ≐ natCode one := by
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (normalize_well_formed _ _ (le_refl one)) (normalize_well_formed _ _ (le_refl one))
    (normalize_preserves_value _ _ (le_refl one)) (natCode_represents one)
    (le_refl one) (le_refl one)
  ipra_lc ZT.toZ_eq (power_zero x)

theorem normalized_power_succ (x j : PTm n) :
    Γ ⊢[PRAAx] normalize (power x (succ j)) one ≐
      multiply (normalize (power x j) one) (normalize (value x) one) := by
  have v := RationalRepresentations.represents_multiply (Γ := Γ) _ _ _ _ _ _
    (normalize_preserves_value (power x j) one (le_refl one))
    (normalize_preserves_value (value x) one (le_refl one))
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (normalize_well_formed _ _ (le_refl one)) (multiply_guard _ _)
    (normalize_preserves_value _ _ (le_refl one)) v (le_refl one)
    (RationalAlgebra.positive_product (le_refl one) (le_refl one))
  ipra_lc ZT.toZ_eq (power_succ x j)

#print axioms normalized_power_zero
#print axioms normalized_power_succ

end LeanProofs.IPRA.Analysis.FiniteExponential
