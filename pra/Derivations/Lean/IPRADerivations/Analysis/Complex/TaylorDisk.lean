import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested Taylor disks covering a rectangle

The center grows quadratically with the height parameter. The outer disk stays
in a positive half-plane, and the inner disk contains the rectangle with a
margin of 1/256 for derivative estimates.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation

open Metric

/-- Integer anchor used in the one-sided endpoint. -/
def anchor (J : ℕ) : ℕ := 1024*(J+12)^2

noncomputable def innerRadius (J : ℕ) : ℝ := anchor J-1/64
noncomputable def outerRadius (J : ℕ) : ℝ := anchor J-1/128

/-- Integer magnitude budget for functions with conductor `q` on the outer disk. -/
def magnitude (q J : ℕ) : ℕ := 2048*(q+1)*(anchor J+1)^2

theorem anchor_ge (J : ℕ) : (1024 : ℝ) ≤ (anchor J : ℝ) := by
  unfold anchor
  push_cast
  nlinarith [sq_nonneg (J : ℝ), Nat.cast_nonneg (α := ℝ) J]

theorem radius_facts (J : ℕ) :
    0 ≤ innerRadius J ∧ innerRadius J < outerRadius J ∧ outerRadius J < (anchor J : ℝ) := by
  unfold innerRadius outerRadius
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [anchor_ge J]

theorem one_le_outerRadius (J : ℕ) : 1 ≤ outerRadius J := by
  unfold outerRadius
  linarith only [anchor_ge J]

theorem relative_gap (J : ℕ) :
    1/((128*anchor J : ℕ) : ℝ) ≤ 1-innerRadius J/outerRadius J := by
  have hR := zero_lt_one.trans_le (one_le_outerRadius J)
  have hlt := (radius_facts J).2.2
  calc
    _ = (1/128 : ℝ)/(anchor J : ℝ) := by push_cast; ring
    _ ≤ (1/128 : ℝ)/outerRadius J :=
      div_le_div_of_nonneg_left (by norm_num) hR hlt.le
    _ = _ := by
      have hdiff : outerRadius J-innerRadius J = 1/128 := by
        unfold innerRadius outerRadius
        ring
      rw [← hdiff, sub_div,div_self hR.ne']

theorem outer_disk_bounds (J : ℕ) {z : ℂ}
    (hz : z ∈ closedBall (anchor J : ℂ) (outerRadius J)) :
    1/128 ≤ z.re ∧ ‖z‖ ≤ 2*(anchor J : ℝ) := by
  let a : ℝ := anchor J
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hdist : ‖z-(a : ℂ)‖ ≤ a-1/128 := by
    simpa only [outerRadius,mem_closedBall,dist_eq_norm,a,Complex.ofReal_natCast] using hz
  have hre := (Complex.abs_re_le_norm (z-(a : ℂ))).trans hdist
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  refine ⟨by linarith only [(abs_le.1 hre).1],(norm_le_norm_sub_add z (a : ℂ)).trans ?_⟩
  rw [Complex.norm_of_nonneg ha]
  linarith only [hdist]

/-- Absorb a bound linear in the conductor into the integer magnitude budget. -/
theorem le_magnitude (q J : ℕ) {x : ℝ}
    (hx : x ≤ 2048*((anchor J : ℝ)+1)^2) :
    (q : ℝ)*x ≤ (magnitude q J : ℝ) := by
  calc
    _ ≤ (q : ℝ)*(2048*((anchor J : ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
    _ ≤ ((q : ℝ)+1)*(2048*((anchor J : ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    _ = _ := by unfold magnitude; push_cast; ring

/-- The rectangle leaves radius 1/256 for a Cauchy derivative estimate. -/
theorem mem_inner_disk_margin_of_rectangle (J : ℕ) {z : ℂ}
    (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖z-(anchor J : ℂ)‖ ≤ innerRadius J-1/256 := by
  let a : ℝ := anchor J
  have ha : 1024 ≤ a := anchor_ge J
  have hrel : |z.re-a| ≤ a-1/32 := abs_le.2 ⟨by linarith only [hleft], by linarith only [hright,ha]⟩
  have h₁ : (z.re-a)^2 ≤ (a-1/32)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hrel 2
  have h₂ : z.im^2 ≤ ((J : ℝ)+8)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hheight 2
  have hgeom : (a-1/32)^2+((J : ℝ)+8)^2 ≤ (a-1/64-1/256)^2 := by
    have heq : a = 1024*((J : ℝ)+12)^2 := by simp [a,anchor]
    nlinarith only [heq, Nat.cast_nonneg (α := ℝ) J, sq_nonneg (J : ℝ)]
  change ‖z-(a : ℂ)‖ ≤ a-1/64-1/256
  have hnorm : ‖z-(a : ℂ)‖^2 = (z.re-a)^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    ring
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by linarith only [ha])
  rw [hnorm]
  exact (add_le_add h₁ h₂).trans hgeom

/-- The exact rectangle of the one-sided endpoint lies in the inner disk. -/
theorem mem_inner_disk_of_rectangle (J : ℕ) {z : ℂ}
    (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖z-(anchor J : ℂ)‖ ≤ innerRadius J :=
  (mem_inner_disk_margin_of_rectangle J hleft hright hheight).trans
    (sub_le_self _ (by norm_num))

/-- Each left-contour disk is included in the inner Taylor disk. -/
theorem left_disk_mem_inner_disk (J : ℕ) {c z : ℂ}
    (hc : c.re = 2) (hc' : |c.im| ≤ (J : ℝ)+1/2) (hz : z ∈ closedBall c (63/32)) :
    ‖z-(anchor J : ℂ)‖ ≤ innerRadius J := by
  have hdist : ‖z-c‖ ≤ (63/32 : ℝ) := by simpa [mem_closedBall,dist_eq_norm] using hz
  have hre := (Complex.abs_re_le_norm (z-c)).trans hdist
  have him := (Complex.abs_im_le_norm (z-c)).trans hdist
  rw [Complex.sub_re,hc] at hre
  rw [Complex.sub_im] at him
  refine mem_inner_disk_of_rectangle J ?_ ?_ ?_
  · linarith only [(abs_le.1 hre).1]
  · linarith only [(abs_le.1 hre).2]
  · linarith only [abs_sub_abs_le_abs_sub z.im c.im, hc', him]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation
