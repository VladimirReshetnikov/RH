import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledLower

/-! # Transferring a rational bound between natural scales -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_multiply natCode_order)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalNaturalProducts (multiply_interchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Only the original scale has to be positive. The rational may have either sign. -/
theorem transfer_bound {V x U D R : PTm n} (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode V) x) (natCode U))
    (price : Γ ⊢[PRAAx] le (D*U) (R*V)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) x) (natCode R) := by
  apply cancel_scale hv
  refine transitive (rationalLE_congr (multiply_interchange _ _ _) (natCode_multiply D U)
    (multiply_monotone _ _ _ (natCode_nonnegative D) h)) ?_
  exact rationalLE_congr (.eqRefl _) (natCode_multiply V R).eqSymm
    (natCode_order _ _ (le_congr (.eqRefl _) (mul_comm R V) price))

#print axioms transfer_bound

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
