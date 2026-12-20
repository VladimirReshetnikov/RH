import IPRADerivations.Analysis.Complex.CoordinateLines
import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalError
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville

/-! # The smoothing kernel on a vertical line

The endpoint estimate bounds the kernel on a strip in the right half-plane.
Cauchy's estimate then controls its variation along each interior line.
-/

set_option autoImplicit false

open LeanProofs.IPRA.Analysis.Complex.CoordinateLines (vertical_sub_norm)

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourKernel

open Complex Set Metric
open OneSidedHorizontalError (smoothingKernel smoothingKernel_right norm_smoothingKernel_le_endpoint)

/-- Kernel amplitude on the strip with real part at least `1/8`. -/
noncomputable def kernelCap (y h : ℕ) : ℝ :=
  8*((((y+h : ℕ) : ℝ)^3)+(y : ℝ)^3)/(h : ℝ)

/-- The Cauchy derivative budget on the narrower strip with real part at
least `1/4`. The Cauchy circle has radius `1/8`. -/
noncomputable def kernelSlope (y h : ℕ) : ℝ := 8*kernelCap y h

theorem kernel_cap (y h : ℕ) (hy : 0 < y) (hh : 0 < h) (z : ℂ) (hl : (1 : ℝ)/8 ≤ z.re) (hr : z.re ≤ 2) :
    ‖smoothingKernel y (y+h : ℕ) h z‖ ≤ kernelCap y h := by
  let Y : ℝ := (y+h : ℕ)
  have hY : 1 ≤ Y := by dsimp [Y]; exact_mod_cast (show 1 ≤ y+h by omega)
  have hhY : (h : ℝ) ≤ Y := by dsimp [Y]; exact_mod_cast Nat.le_add_left h y
  have hK : ‖smoothingKernel y Y h z‖ ≤ Y^z.re / ‖z‖ := by
    simpa only [Y, Nat.cast_add] using norm_smoothingKernel_le_endpoint (z := z)
      (Nat.cast_pos.2 hy) (Nat.cast_pos.2 hh) ((by norm_num : (0 : ℝ) ≤ 1/8).trans hl)
  calc
    _ ≤ Y^2 / (1/8) := hK.trans (div_le_div₀ (sq_nonneg Y)
      ((Real.rpow_le_rpow_of_exponent_le hY hr).trans_eq (Real.rpow_two Y))
      (by norm_num) (hl.trans (Complex.re_le_norm z)))
    _ = 8*Y^2 := by ring
    _ ≤ kernelCap y h := by
      unfold kernelCap
      rw [le_div_iff₀ (Nat.cast_pos.2 hh : (0 : ℝ) < h), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hhY (sq_nonneg Y)).trans ?_) (by norm_num)
      rw [← pow_succ]
      exact le_add_of_nonneg_right (by positivity)

/-- Distance between queries on a fixed vertical line. -/
theorem line_sub_norm (c t u : ℝ) : ‖(⟨c,t⟩ : ℂ)-⟨c,u⟩‖ = |t-u| :=
  vertical_sub_norm c t u

/-- Uniform change in the exact kernel when only the ordinate varies. -/
theorem kernel_change (y h : ℕ) (hy : 0 < y) (hh : 0 < h) (c t u : ℝ)
    (hc : c ∈ Icc (1/4 : ℝ) 1) :
    ‖smoothingKernel y (y+h : ℕ) h ⟨c,t⟩-smoothingKernel y (y+h : ℕ) h ⟨c,u⟩‖ ≤
      kernelSlope y h*|t-u| := by
  let K := smoothingKernel y (y+h : ℕ) h
  let U := {z : ℂ | 0 < z.re}
  let A : Set ℂ := Complex.reLm ⁻¹' Icc (1/4 : ℝ) 1
  have holomorphic : DifferentiableOn ℂ K U := smoothingKernel_right _ _ _
    (Nat.cast_pos.2 hy) (Nat.cast_pos.2 (Nat.add_pos_left hy h)) (Nat.cast_pos.2 hh)
  have closedDisk (z : ℂ) (hz : z ∈ A) (w : ℂ) (hw : w ∈ closedBall z (1/8)) : w.re ∈ Icc (1/8 : ℝ) 2 := by
    change z.re ∈ Icc (1/4 : ℝ) 1 at hz
    rw [mem_closedBall, dist_eq_norm] at hw
    have hd := (Complex.abs_re_le_norm (w-z)).trans hw
    rw [Complex.sub_re] at hd
    exact ⟨by linarith only [hz.1, (abs_le.1 hd).1], by linarith only [hz.2, (abs_le.1 hd).2]⟩
  have deriv_bound (z : ℂ) (hz : z ∈ A) : ‖deriv K z‖ ≤ kernelSlope y h := by
    have disk : closedBall z (1/8 : ℝ) ⊆ U := fun w hw =>
      (by norm_num : (0 : ℝ) < 1/8).trans_le (closedDisk z hz w hw).1
    have r := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1/8) (holomorphic.diffContOnCl_ball disk) fun w hw => by
        have side := closedDisk z hz w (sphere_subset_closedBall hw)
        exact kernel_cap y h hy hh w side.1 side.2
    exact r.trans_eq (by unfold kernelSlope; ring)
  have differentiable (z : ℂ) (hz : z ∈ A) : DifferentiableAt ℂ K z := by
    change z.re ∈ Icc (1/4 : ℝ) 1 at hz
    have hu : z ∈ U := (by norm_num : (0 : ℝ) < 1/4).trans_le hz.1
    have openU : IsOpen U := isOpen_lt continuous_const continuous_re
    exact holomorphic.differentiableAt (openU.mem_nhds hu)
  have convex : Convex ℝ A := (convex_Icc (1/4 : ℝ) 1).linear_preimage Complex.reLm
  have changeBound := convex.norm_image_sub_le_of_norm_deriv_le differentiable deriv_bound
    (show (⟨c,u⟩ : ℂ) ∈ A from hc) (show (⟨c,t⟩ : ℂ) ∈ A from hc)
  simpa only [K,line_sub_norm] using changeBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourKernel
