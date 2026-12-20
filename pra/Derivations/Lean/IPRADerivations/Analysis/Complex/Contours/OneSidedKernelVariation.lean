import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalError
import IPRADerivations.Analysis.Complex.Contours.OneSidedPoleSums
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Variation of the smoothing kernel away from its poles

A derivative estimate on a convex half-plane controls the numerator.
For the reciprocal factors only the distances at the two endpoints
matter. The segment between them need not avoid the poles.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedKernelVariation

open OneSidedHorizontalError (smoothingKernel norm_power_le_cube)
open RetainedRightContourPoleQuadrature (mul_difference inv_cap inv_difference)
open Set

/-- A single derivative bound controls changes in either coordinate. -/
theorem power_change {N : ℝ} (hN : 1 ≤ N) {z w : ℂ} (hz : z.re ≤ 2) (hw : w.re ≤ 2) :
    ‖(N : ℂ)^(z+1) - (N : ℂ)^(w+1)‖ ≤ N^4 * ‖z-w‖ := by
  let A := Complex.reLm ⁻¹' Iic (2 : ℝ)
  have hc : Convex ℝ A := (convex_Iic _).linear_preimage Complex.reLm
  have hp := zero_lt_one.trans_le hN
  have hl : ‖Complex.log (N : ℂ)‖ ≤ N := by
    rw [← Complex.ofReal_log hp.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hN)]
    exact (Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  have hd (x : ℂ) : HasDerivAt (fun v : ℂ => (N : ℂ)^(v+1))
      ((N : ℂ)^(x+1)*Complex.log (N : ℂ)) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).add_const (1 : ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hp.ne'))
  refine hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => ?_) (show w ∈ A from hw) (show z ∈ A from hz)
  rw [norm_mul, pow_succ]
  exact mul_le_mul (norm_power_le_cube hN hx) hl (norm_nonneg _) (by positivity)

private noncomputable def reciprocal (z : ℂ) : ℂ := z⁻¹ * (z+1)⁻¹

variable {η : ℝ} {z w : ℂ}

private theorem reciprocal_cap (hη : 0 < η) (hz : η ≤ ‖z‖ ∧ η ≤ ‖z+1‖) :
    ‖reciprocal z‖ ≤ 1/η^2 := by
  rw [reciprocal, norm_mul, ← one_div_pow, pow_two]
  exact mul_le_mul (inv_cap _ η hη hz.1) (inv_cap _ η hη hz.2) (norm_nonneg _) (by positivity)

private theorem reciprocal_change (hη : 0 < η)
    (hz : η ≤ ‖z‖ ∧ η ≤ ‖z+1‖) (hw : η ≤ ‖w‖ ∧ η ≤ ‖w+1‖) :
    ‖reciprocal z-reciprocal w‖ ≤ 2/η^3 * ‖z-w‖ := by
  have h := inv_difference _ _ η hη hz.2 hw.2
  rw [add_sub_add_right_eq_sub] at h
  refine (mul_difference z⁻¹ (z+1)⁻¹ w⁻¹ (w+1)⁻¹).trans ?_
  exact (add_le_add
    (mul_le_mul (inv_difference _ _ η hη hz.1 hw.1) (inv_cap _ η hη hz.2)
      (norm_nonneg _) (by positivity))
    (mul_le_mul (inv_cap _ η hη hw.1) h (norm_nonneg _) (by positivity))).trans_eq (by ring)

/-- A modulus for the smoothing kernel on points separated from zero and minus one. -/
theorem kernel_change {y Y h : ℝ} (hy : 1 ≤ y) (hY : 1 ≤ Y) (hh : 0 ≤ h) (hη : 0 < η)
    (hz : z.re ≤ 2) (hw : w.re ≤ 2)
    (hz' : η ≤ ‖z‖ ∧ η ≤ ‖z+1‖) (hw' : η ≤ ‖w‖ ∧ η ≤ ‖w+1‖) :
    ‖smoothingKernel y Y h z - smoothingKernel y Y h w‖ ≤
      ((Y^4+y^4)/η^2 + 2*(Y^3+y^3)/η^3)/h * ‖z-w‖ := by
  let A := fun v : ℂ => (Y : ℂ)^(v+1)-(y : ℂ)^(v+1)
  have split (v : ℂ) : smoothingKernel y Y h v = A v*reciprocal v/(h : ℂ) := by
    simp only [smoothingKernel, A, reciprocal, div_eq_mul_inv, mul_inv_rev]
    ring
  have hA : ‖A z - A w‖ ≤ (Y^4+y^4)*‖z-w‖ := by
    dsimp only [A]
    rw [sub_sub_sub_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (power_change hY hz hw) (power_change hy hz hw))
  have hB : ‖A w‖ ≤ Y^3+y^3 :=
    (norm_sub_le _ _).trans (add_le_add (norm_power_le_cube hY hw) (norm_power_le_cube hy hw))
  rw [split, split, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
  refine (div_le_div_of_nonneg_right ((mul_difference _ _ _ _).trans (add_le_add
    (mul_le_mul hA (reciprocal_cap hη hz') (norm_nonneg _) (by positivity))
    (mul_le_mul hB (reciprocal_change hη hz' hw') (norm_nonneg _) (by positivity)))) hh).trans_eq ?_
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedKernelVariation

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourPoleQuadrature

open Set
open OneSidedHorizontalError (smoothingKernel)

private theorem horizontal_distances (x T : ℝ) :
    |T| ≤ ‖(⟨x,T⟩ : ℂ)‖ ∧ |T| ≤ ‖(⟨x,T⟩ : ℂ)+1‖ :=
  ⟨Complex.abs_im_le_norm _, by simpa using Complex.abs_im_le_norm ((⟨x,T⟩ : ℂ)+1)⟩

/-- Kernel amplitude on one complete horizontal edge. -/
noncomputable def kernelCap (y h : ℕ) (T : ℝ) : ℝ :=
  (((y+h : ℕ) : ℝ)^3+(y : ℝ)^3)/((h : ℝ)*|T|^2)

/-- Kernel modulus in the real abscissa, for either sign of the height. -/
noncomputable def kernelSlope (y h : ℕ) (T : ℝ) : ℝ :=
  ((((y+h : ℕ) : ℝ)^4+(y : ℝ)^4)/|T|^2+
    2*(((y+h : ℕ) : ℝ)^3+(y : ℝ)^3)/|T|^3)/(h : ℝ)

theorem kernel_cap (y h : ℕ) (hy : 0 < y) (T x : ℝ) (hT : T ≠ 0) (hx : x ≤ 2) :
    ‖smoothingKernel y (y+h : ℕ) h ⟨x,T⟩‖ ≤ kernelCap y h T := by
  exact OneSidedHorizontalError.norm_smoothingKernel_le_of_clearance
    (by exact_mod_cast hy) (by exact_mod_cast Nat.add_pos_left hy h) (Nat.cast_nonneg h)
    (abs_pos.mpr hT) hx (horizontal_distances x T).1 (horizontal_distances x T).2

theorem kernel_change (y h : ℕ) (hy : 0 < y) (T x u : ℝ) (hT : T ≠ 0)
    (hx : x ∈ Icc 0 2) (hu : u ∈ Icc 0 2) :
    ‖smoothingKernel y (y+h : ℕ) h ⟨x,T⟩-smoothingKernel y (y+h : ℕ) h ⟨u,T⟩‖ ≤
      kernelSlope y h T*|x-u| := by
  simpa only [kernelSlope, OneSidedPoleSums.horizontal_sub_norm] using
    OneSidedKernelVariation.kernel_change (y := (y : ℝ)) (Y := ((y+h : ℕ) : ℝ))
      (z := ⟨x,T⟩) (w := ⟨u,T⟩) (by exact_mod_cast hy)
      (by exact_mod_cast Nat.add_pos_left hy h) (Nat.cast_nonneg h)
      (abs_pos.mpr hT) hx.2 hu.2 (horizontal_distances x T) (horizontal_distances u T)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourPoleQuadrature
