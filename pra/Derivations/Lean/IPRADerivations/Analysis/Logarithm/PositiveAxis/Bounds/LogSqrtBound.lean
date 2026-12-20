import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A square root bound for the real logarithm -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

/-- Apply the tangent bound to both factors of `√x = (√x / 2) * 2`. -/
theorem log_le_sqrt_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs := Real.sqrt_pos.2 hx
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 2 by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx.le] at h
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end LeanProofs.IPRA.Analysis
