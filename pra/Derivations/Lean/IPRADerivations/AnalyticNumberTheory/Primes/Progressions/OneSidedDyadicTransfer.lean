import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.OneSidedCharacterTransfer
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicDifference
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary floors for the original comparator

Take the two-cutoff character difference before applying the binary
floors. The remaining floor error is bounded by two units, with the
same signed convention as the report and the object endpoint.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedDyadicTransfer

open OneSidedCharacterTransfer (comparator comparator_positive HasCharacterBounds log_comparator_difference_le)

private theorem scale_ge_two {m n : ℕ} {L : ℝ} (hm : 0 < m) (hn : 100 ≤ n) (hL : 1 ≤ L) :
    (2 : ℝ) ≤ (m : ℝ)*Real.sqrt n*L^2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (2 : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast (show 4 ≤ n by omega)
  exact (hs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hm')).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))

/-- The two individual-character bounds imply the report’s signed floor
bound for the original gcd product. -/
theorem comparator_dyadic_bound (m n : ℕ) (L : ℝ) (hm : 0 < m) (hn : 100 ≤ n) (hL : 1 ≤ L)
    (hc : HasCharacterBounds m n 6500 L) :
    |(dyadicDifference (comparator m (2*n)) (comparator m n) : ℝ)| ≤ 45501*m*Real.sqrt n*L^2 := by
  let W := (m : ℝ)*Real.sqrt n*L^2
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have h2W : 2 ≤ W := scale_ge_two hm hn hL
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : (2+Real.sqrt 2)/Real.log 2 ≤ 7 := by
    apply (div_le_iff₀ hlog).2
    linarith only [Real.sqrt_two_lt_three_halves, Real.log_two_gt_d9]
  have hcharacter := log_comparator_difference_le m n 6500 L hm hc
  have hp : (6500 : ℝ)*(2+Real.sqrt 2)*(m : ℝ)*Real.sqrt n*L^2 =
      (2+Real.sqrt 2)*(6500*W) := by dsimp only [W]; ring
  rw [hp] at hcharacter
  calc
    _ ≤ |(Real.log (comparator m (2*n) : ℝ)-2*Real.log (comparator m n : ℝ))/Real.log 2|+2 :=
      abs_dyadic_le _ _ (comparator_positive _ _) (comparator_positive _ _)
    _ ≤ (2+Real.sqrt 2)/Real.log 2*(6500*W)+2 := by
      rw [abs_div, abs_of_pos hlog]
      rw [div_mul_eq_mul_div]
      exact add_le_add_left (div_le_div_of_nonneg_right hcharacter hlog.le) _
    _ ≤ 7*(6500*W)+2 := by gcongr
    _ ≤ _ := by dsimp only [W] at *; linarith only [h2W]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedDyadicTransfer
