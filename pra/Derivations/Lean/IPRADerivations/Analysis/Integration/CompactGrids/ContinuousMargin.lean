import Mathlib.Analysis.SpecificLimits.Basic

/-! # Passing uniform lower bounds from rational subdivisions to a closed interval -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourContinuousMargin

open Set Filter

/-- For one fixed continuous function, bounds at every rational
subdivision extend to the full original vertical interval. -/
theorem lower_of_mesh (H : ℕ) (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ)
    (h : ∀ (S j : ℕ), 0 < S → j ≤ 2*(S*H) → c ≤ f ((j : ℝ)/S-H)) :
    ∀ t ∈ Icc (-(H : ℝ)) H, c ≤ f t := by
  intro t ht
  have hx : 0 ≤ t + (H : ℝ) := by linarith only [ht.1]
  have hl := ((tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop).sub_const (H : ℝ)
  rw [add_sub_cancel_right] at hl
  refine ge_of_tendsto (hf.continuousAt.tendsto.comp hl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with S hS
  refine h S ⌊(t + (H : ℝ)) * S⌋₊ hS (Nat.floor_le_of_le ?_)
  push_cast
  rw [mul_comm (S : ℝ) (H : ℝ), ← mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add ht.2 le_rfl) (Nat.cast_nonneg _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourContinuousMargin
