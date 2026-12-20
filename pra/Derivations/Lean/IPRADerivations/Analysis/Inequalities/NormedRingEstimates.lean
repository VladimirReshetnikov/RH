import Mathlib.Analysis.Normed.Ring.Basic

/-! # Error bounds in seminormed rings -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.NormedRingEstimates

/-- Bound the change of a product by the changes of its two factors. -/
theorem mul_difference {A : Type*} [NonUnitalSeminormedRing A] (a b c d : A) :
    ‖a*b-c*d‖ ≤ ‖a-c‖*‖b‖+‖c‖*‖b-d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c*b) _).trans ?_
  rw [← sub_mul, ← mul_sub]
  exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

/-- Combine the moduli of two factors with bounds at opposite endpoints. -/
theorem norm_mul_sub_mul_le_of_change {A : Type*} [NonUnitalSeminormedRing A]
    {a b c d : A} {L M B C δ : ℝ}
    (first : ‖a-c‖ ≤ L*δ) (second : ‖b-d‖ ≤ M*δ) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C) :
    ‖a*b-c*d‖ ≤ (L*B+C*M)*δ := by
  refine (mul_difference a b c d).trans ?_
  rw [add_mul, mul_right_comm L B, mul_assoc C]
  exact add_le_add
    (mul_le_mul first hb (norm_nonneg _) ((norm_nonneg _).trans first))
    (mul_le_mul hc second (norm_nonneg _) ((norm_nonneg _).trans hc))

/-- Transport an estimate for `R - T * c` to approximations `r` and `t`.
Only the error in `t` is multiplied by the bound on `c`. -/
theorem norm_sub_mul_le_of_errors {A : Type*} [NonUnitalSeminormedRing A]
    {r t c R T : A} {e₁ e₂ e₃ E : ℝ}
    (first : ‖r - R‖ ≤ e₁) (middle : ‖R - T * c‖ ≤ e₂)
    (last : ‖t - T‖ ≤ e₃) (cap : ‖c‖ ≤ E) :
    ‖r - t * c‖ ≤ e₁ + e₂ + e₃ * E := by
  refine (norm_sub_le_norm_sub_add_norm_sub r (T * c) (t * c)).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le_norm_sub_add_norm_sub r R (T * c)).trans (add_le_add first middle)
  · rw [norm_sub_rev, ← sub_mul]
    exact norm_mul_le_of_le last cap

end LeanProofs.IPRA.Analysis.NormedRingEstimates
