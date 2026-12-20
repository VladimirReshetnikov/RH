import IPRADerivations.Analysis.Complex.CoordinateLines
import IPRADerivations.Analysis.Complex.Contours.OneSidedKernelBins

/-!
# The left contour integral over the report's signed bins

Enlarge the absolute integral to both complete collections of unit bins.
The exact bin majorant specializes to the original selected vertical
line, with endpoints shared by adjacent integrals.
-/

set_option autoImplicit false

open LeanProofs.IPRA.Analysis.Complex.CoordinateLines (continuous_vertical_line)

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLeftKernelBudget

open Complex MeasureTheory Set
open QuarticTaylorContour (bins bottom sum_signed_bins weight)
open OneSidedKernelBins (norm_smoothingKernel_left_bin)
open OneSidedHorizontalError (smoothingKernel smoothingKernel_right)
open OneSidedLocalMajorant (phi)
open OneSidedSplitPolynomial (splitPolynomial)
open scoped Interval BigOperators

theorem integral_signed_bins (J : ℕ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in -((J : ℝ)+1)..((J : ℝ)+1), f t) =
      ∑ b ∈ bins J, ∫ t in bottom b..(bottom b+1), f t := by
  have units (g : ℝ → ℝ) (hg : Continuous g) :
      (∑ j ∈ Finset.range (J+1), ∫ t in (j : ℝ)..((j : ℝ)+1), g t) =
        ∫ t in (0 : ℝ)..((J : ℝ)+1), g t := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
      intervalIntegral.sum_integral_adjacent_intervals
        (μ := volume) (a := fun j : ℕ => (j : ℝ)) (n := J+1)
        (fun j _ => hg.intervalIntegrable (j : ℝ) ((j+1 : ℕ) : ℝ))
  have below := units (fun t => f (-t)) (hf.comp continuous_neg)
  simp only [intervalIntegral.integral_comp_neg, neg_zero] at below
  rw [sum_signed_bins, Finset.sum_add_distrib]
  simp only [bottom, Bool.false_eq_true, ite_false, ite_true, sub_add_cancel]
  simp_rw [show ∀ j : ℕ, -(j : ℝ)-1 = -((j : ℝ)+1) from fun j => by ring]
  rw [units f hf, below]
  exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-((J : ℝ)+1)) 0)
    (hf.intervalIntegrable 0 ((J : ℝ)+1))).symm.trans (_root_.add_comm _ _)

/-- The weighted unit-bin budget controls any shortened vertical line at
the same selected abscissa. -/
theorem weighted_left_integral_le (f : ℝ → ℂ) (hf : Continuous f)
    (H J : ℕ) {y h c T : ℝ}
    (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hH : y ≤ h*(H : ℝ)) (hc : c ∈ Icc (1/4 : ℝ) (3/8))
    (hT₀ : 0 ≤ T) (hT : T ≤ (J : ℝ)+1) :
    ‖∫ t in -T..T, f t*smoothingKernel y (y+h) h ⟨c,t⟩‖ ≤
      y^(3/8 : ℝ)*(∑ b ∈ bins J, weight H b.1*(∫ t in bottom b..(bottom b+1), ‖f t‖)) := by
  let K := smoothingKernel y (y+h) h
  let w := fun t : ℝ => (⟨c,t⟩ : ℂ)
  let F := fun t : ℝ => ‖f t*K (w t)‖
  have hw : Continuous w := continuous_vertical_line c
  have hKc : Continuous (K ∘ w) := by
    rw [← continuousOn_univ]
    refine (smoothingKernel_right y (y+h) h (by linarith) (by linarith) hh).continuousOn.comp
      hw.continuousOn (fun t _ => ?_)
    change 0 < c
    linarith [hc.1]
  have hFc : Continuous F := (hf.mul hKc).norm
  have hmono : (∫ t in -T..T, F t) ≤ ∫ t in -((J : ℝ)+1)..((J : ℝ)+1), F t :=
    intervalIntegral.integral_mono_interval (neg_le_neg hT) (neg_le_self hT₀) hT
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hFc.intervalIntegrable _ _)
  refine (intervalIntegral.norm_integral_le_integral_norm (neg_le_self hT₀)).trans (hmono.trans ?_)
  rw [integral_signed_bins J F hFc]
  have hbin (b : ℕ × Bool) : (∫ t in bottom b..(bottom b+1), F t) ≤
      y^(3/8 : ℝ)*weight H b.1*(∫ t in bottom b..(bottom b+1), ‖f t‖) := by
    let B := y^(3/8 : ℝ)*weight H b.1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hFc.intervalIntegrable _ _)
      ((continuous_const.mul hf.norm).intervalIntegrable _ _)
    intro t ht
    change ‖f t*K (w t)‖ ≤ B*‖f t‖
    rw [norm_mul, _root_.mul_comm B]
    exact mul_le_mul_of_nonneg_left (norm_smoothingKernel_left_bin H b hy hh hsmall hH hc ht) (norm_nonneg _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  exact (hbin b).trans_eq (by ring)

/-- Nonvanishing on the selected left line gives a continuous
logarithmic derivative along the line. -/
theorem continuous_phi_left {ι : Type*} (s : Finset ι) (α : ι → ℂ) (lead : ℂ) (c : ℝ)
    (hP : ∀ t : ℝ, (splitPolynomial s α lead).eval ⟨c,t⟩ ≠ 0) :
    Continuous fun t : ℝ => phi s α lead 0 ⟨c,t⟩ := by
  exact OneSidedLocalMajorant.continuous_phi_comp (continuous_vertical_line c) hP (Or.inl rfl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLeftKernelBudget
