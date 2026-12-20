import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Ring.Basic

/-! # Bounds for finite products and their individual factors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.NormedRingEstimates

open scoped BigOperators

variable {ι A : Type*} [NormedCommRing A] [NormOneClass A]

theorem norm_product_le (s : Finset ι) (f : ι → A) {U : ℝ} (h : ∀ j ∈ s, ‖f j‖ ≤ U) :
    ‖∏ j ∈ s, f j‖ ≤ U ^ s.card := by
  refine (s.norm_prod_le f).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h

/-- Keep the chosen factor and bound all other factors by the same constant. -/
theorem norm_prod_le_factor_mul_pow [DecidableEq ι] (s : Finset ι) (f : ι → A)
    {U : ℝ} (h : ∀ j ∈ s, ‖f j‖ ≤ U) {i : ι} (hi : i ∈ s) :
    ‖∏ j ∈ s, f j‖ ≤ ‖f i‖ * U ^ (s.card - 1) := by
  rw [← Finset.mul_prod_erase s f hi, ← Finset.card_erase_of_mem hi]
  exact norm_mul_le_of_le le_rfl (norm_product_le (s.erase i) f fun j hj => h j (Finset.mem_of_mem_erase hj))

/-- The leading multiplier and the remaining factors together account for
exactly `s.card` powers of the common bound. -/
theorem norm_factor_ge_of_product_margin [DecidableEq ι] (s : Finset ι) (f : ι → A)
    {b : A} {U μ : ℝ} (hU : 0 < U) (hb : ‖b‖ ≤ U) (h : ∀ j ∈ s, ‖f j‖ ≤ U)
    (hm : μ ≤ ‖b * (∏ j ∈ s, f j)‖) {i : ι} (hi : i ∈ s) :
    μ / U ^ s.card ≤ ‖f i‖ := by
  refine (div_le_iff₀ (pow_pos hU _)).2 (hm.trans ?_)
  refine (norm_mul_le_of_le hb (norm_prod_le_factor_mul_pow s f h hi)).trans_eq ?_
  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i,hi⟩)]

end LeanProofs.IPRA.Analysis.NormedRingEstimates
