import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Eliminate a signed rational between two scaled natural bounds

The coefficients can be zero. The proof uses monotonicity of
multiplication by a natural, without division by the middle term. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_nonnegative add_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative multiply_add add_congr)
open RationalDivision (subtract add_subtract_cancel rationalEq_trans rationalEq_of_eq rationalEq_recode)
open RationalOrthogonalBasis (rationalLE_of_rationalEq_left le_of_natCode_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem eliminate {A B C D E F : PTm n}
    (lo : Γ ⊢[PRAAx] rationalLE (subtract (natCode A) (natCode B)) (multiply (natCode C) E))
    (hi : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) E) (natCode F)) :
    Γ ⊢[PRAAx] le (D*A) (C*F+D*B) := by
  let c := natCode C
  let d := natCode D
  have h := rationalLE_of_rationalEq_left
    (rationalEq_trans (rationalEq_of_eq (add_subtract_cancel _ _)) (rationalEq_recode _))
    (add_monotone _ _ _ _ lo (reflexive (natCode B)))
  have swap := (multiply_associative (Γ := Γ) d c E).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative d c) (.eqRefl E)).eqTrans (multiply_associative c d E))
  have eq := (multiply_add (Γ := Γ) d (multiply c E) (natCode B)).eqTrans
    (add_congr swap (natCode_multiply D B))
  have left := rationalLE_congr (natCode_multiply D A) eq
    (multiply_monotone d _ _ (natCode_nonnegative _) h)
  have right := rationalLE_congr (.eqRefl _) (natCode_multiply C F)
    (multiply_monotone c _ _ (natCode_nonnegative _) hi)
  exact le_of_natCode_le (transitive left (rationalLE_congr (.eqRefl _) (natCode_add _ _)
    (add_monotone _ _ _ _ right (reflexive _))))

#print axioms eliminate

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
