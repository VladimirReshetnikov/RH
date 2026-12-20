import IPRADerivations.Analysis.Complex.Contours.OneSidedKernelVariation
import IPRADerivations.Analysis.Complex.CoordinateLines
import IPRADerivations.Analysis.Integration.IntervalBounds

/-! # Weighted horizontal integrals and the clearance of indexed poles -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourEulerComparison

open Set
open LeanProofs.IPRA.Analysis (norm_weighted_integral_sub_le)
open LeanProofs.IPRA.Analysis.Complex.CoordinateLines (continuous_horizontal_line)
open OneSidedHorizontalError (smoothingKernel smoothingKernel_right)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial)
open RetainedHorizontalContourPoleQuadrature (kernelCap kernel_cap)
open scoped Interval BigOperators

/-- Left-to-right integral on the horizontal edge at signed height `t`. -/
noncomputable def horizontalIntegral (y h : ℕ) (c t : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ x in c..2, smoothingKernel y (y+h : ℕ) h ⟨x,t⟩*g x

/-- The sum of the poles of the split polynomial at the indicated height,
with one contribution for each occurrence in the indexed list. -/
noncomputable def horizontalPoles {ι : Type*} (s : Finset ι) (α : ι → ℂ) (t x : ℝ) : ℂ :=
  ∑ i ∈ s, ((⟨x,t⟩ : ℂ)-α i)⁻¹

/-- On a horizontal segment in the right half-plane, the kernel cap converts
a pointwise discrepancy into an integral error. -/
theorem norm_horizontalIntegral_sub_le {y h : ℕ} {c t E : ℝ}
    (hy : 0 < y) (hh : 0 < h) (hc : 0 < c) (hc₂ : c ≤ 2) (ht : t ≠ 0)
    {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc c 2)) (hg : ContinuousOn g (Icc c 2))
    (herr : ∀ x ∈ Icc c 2, ‖f x-g x‖ ≤ E) :
    ‖horizontalIntegral y h c t f-horizontalIntegral y h c t g‖ ≤ (2-c)*kernelCap y h t*E := by
  refine norm_weighted_integral_sub_le hc₂ (fun x => smoothingKernel y (y+h : ℕ) h ⟨x,t⟩)
    f g ?_ hf hg (fun x hx => kernel_cap y h hy t x ht hx.2) herr
  exact (smoothingKernel_right _ _ _ (Nat.cast_pos.2 hy)
    (Nat.cast_pos.2 (Nat.add_pos_left hy h)) (Nat.cast_pos.2 hh)).continuousOn.comp
    (continuous_horizontal_line t).continuousOn fun _ hx => hc.trans_le hx.1

/-- On the horizontal line the clearance in the imaginary coordinate supplies
a uniform norm lower bound for the split polynomial. -/
theorem split_lower_of_clearance {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (lead : ℂ) (t η x : ℝ) (hη : 0 ≤ η) (hsep : ∀ i ∈ s, η ≤ |t-(α i).im|) :
    ‖lead‖*η^s.card ≤ ‖(splitPolynomial s α lead).eval ⟨x,t⟩‖ := by
  rw [eval_splitPolynomial,norm_mul,Complex.norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hη) (fun i hi =>
    (hsep i hi).trans (Complex.abs_im_le_norm ((⟨x,t⟩ : ℂ)-α i)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourEulerComparison
