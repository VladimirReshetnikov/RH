import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalAbelUpdate
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # An upper bound for a rational Abel sum

Let a−b be the weighted difference and p−q the ordinary difference.
As long as p−q ≤ H, the remaining allowance H−(p−q) is nonnegative.
A decrease in the weight can therefore only lower the potential. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbel

open_ipra
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE reflexive transitive)
open RationalArithmetic (add)
open RationalDivision (subtract add_subtract_cancel_left rationalEq_of_eq rationalEq_trans
  rationalEq_recode rationalEq_refl rationalEq_multiply_one_left)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalOrderLaws (diff_nonneg product_nonneg rationalLE_add_nonneg
  rationalLE_of_rationalEq rationalLE_of_rationalEq_left rationalLE_of_add_nonneg)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b p q H w t : PTm n}

theorem start (hH : Γ ⊢[PRAAx] rationalLE scalarZero H)
    (hw : Γ ⊢[PRAAx] rationalLE w scalarOne) :
    Γ ⊢[PRAAx] rationalLE (potential scalarZero scalarZero scalarZero scalarZero H w) H :=
  rationalLE_of_rationalEq (at_zero H w).eqSymm (rationalEq_multiply_one_left H)
    (multiply_monotone_right _ _ _ (nonneg_num_of_rationalLE_zero hH) hw)

theorem decrease (bound : Γ ⊢[PRAAx] rationalLE (potential a b p q H w) H)
    (cap : Γ ⊢[PRAAx] rationalLE p (add q H)) (drop : Γ ⊢[PRAAx] rationalLE t w) :
    Γ ⊢[PRAAx] rationalLE (potential a b p q H t) H :=
  transitive (rationalLE_add_nonneg (reflexive _)
    (multiply_monotone_right _ _ _ (nonneg_num_of_rationalLE_zero (diff_nonneg cap)) drop)) bound

theorem finish (bound : Γ ⊢[PRAAx] rationalLE (potential a b p q H w) H)
    (cap : Γ ⊢[PRAAx] rationalLE p (add q H)) (hw : Γ ⊢[PRAAx] rationalLE scalarZero w) :
    Γ ⊢[PRAAx] rationalLE a (add b H) := by
  have lo := product_nonneg hw (diff_nonneg cap)
  have sub : Γ ⊢[PRAAx] rationalLE (subtract a b) H :=
    transitive (rationalLE_of_add_nonneg lo (rationalEq_refl _)) bound
  exact rationalLE_of_rationalEq_left (rationalEq_trans
    (rationalEq_of_eq (add_subtract_cancel_left b a)) (rationalEq_recode a))
    (rationalLE_add_nonneg (reflexive _) sub)

#print axioms start
#print axioms decrease
#print axioms finish

end LeanProofs.IPRA.Analysis.RationalAbel
