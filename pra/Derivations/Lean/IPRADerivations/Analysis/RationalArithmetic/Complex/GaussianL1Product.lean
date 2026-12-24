import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianL1

/-! # The reverse product inequality for the Gaussian ℓ¹ norm -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.GaussianL1

open_ipra
open ComplexLogarithmRemainder (mul add normSq normSq_mul)
open GaussianRootAlgebra (sub equal equal_of_values re_add im_add re_sub im_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The product can lose a factor of two in the sum of absolute coordinates. -/
theorem factors_le (a b : PTm n) :
    Γ ⊢[PRAAx] le (norm1 a * norm1 b) (two * norm1 (mul a b)) := by
  apply Common.le_of_sq_le
  refine le_trans (b := two * two * (normSq a * normSq b)) ?_ ?_
  · exact le_congr (by ipra_ring) (by ipra_ring)
      (Common.mul_le_mul (norm1_square_le_two_normSq a) (norm1_square_le_two_normSq b))
  · exact le_congr (congrMul (.eqRefl _) (normSq_mul a b)) (by ipra_ring)
      (mul_le_mul_left (two * two) (normSq_le_norm1_square (mul a b)))

theorem norm1_le_add_diff (a b : PTm n) :
    Γ ⊢[PRAAx] le (norm1 a) (norm1 b + norm1 (sub a b)) := by
  have e : Γ ⊢[PRAAx] equal (add b (sub a b)) a := by
    apply equal_of_values <;> simp only [re_add,im_add,re_sub,im_sub] <;> ring
  exact le_congr (norm1_equal e) (.eqRefl _) (norm1_add b _)

theorem norm1_le_add_diff_right (a b : PTm n) :
    Γ ⊢[PRAAx] le (norm1 b) (norm1 a + norm1 (sub a b)) := by
  have e : Γ ⊢[PRAAx] equal (sub a (sub a b)) b := by
    apply equal_of_values <;> simp only [re_sub,im_sub] <;> ring
  exact le_congr (norm1_equal e) (.eqRefl _) (norm1_sub a _)

#print axioms factors_le
#print axioms norm1_le_add_diff
#print axioms norm1_le_add_diff_right

end LeanProofs.IPRA.Analysis.GaussianL1
