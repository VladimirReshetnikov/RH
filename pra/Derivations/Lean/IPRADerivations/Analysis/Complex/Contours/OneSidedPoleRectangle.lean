import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalComparison
import IPRADerivations.Analysis.Complex.Contours.OneSidedRectangleResidues

/-! # Signed edge integrals for a finite family of weighted poles -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSignedContour

open Complex Set
open OneSidedRectangleIntegral (boundary region rectIntegral)
open OneSidedRectangleResidues (crossed weighted_pole_sum_integral)
open OneSidedHorizontalError (smoothingKernel smoothingKernel_right)
open RetainedHorizontalContourEulerComparison (horizontalIntegral horizontalPoles)
open scoped Interval BigOperators

/-- The upward integral of the pole sum along either vertical edge. -/
noncomputable def verticalPoleIntegral {ι : Type*} (y h : ℕ) (s : Finset ι) (α : ι → ℂ) (x T : ℝ) : ℂ :=
  ∫ t in -T..T, Complex.I*smoothingKernel y (y+h : ℕ) h ⟨x,t⟩*
    (∑ i ∈ s, ((⟨x,t⟩ : ℂ)-α i)⁻¹)

/-- The left edge enters the counterclockwise contour with a minus sign. -/
noncomputable def leftIntegral (y h : ℕ) (s : Finset ℕ) (α : ℕ → ℂ) (c T : ℝ) : ℂ :=
  verticalPoleIntegral y h s α c T

/-- The positive pole sum gives the signed combination of the four edges
for any rectangle between two positive abscissas with right endpoint two. -/
theorem weighted_roots_rectangle {ι : Type*} (s : Finset ι) (α : ι → ℂ) (c T : ℝ) (y h : ℕ)
    (hc : 0 < c) (hc₂ : c ≤ 2) (hT : 0 ≤ T) (hy : 0 < y) (hh : 0 < h)
    (clearance : ∀ i ∈ s, α i ∉ boundary c 2 (-T) T) :
    horizontalIntegral y h c (-T) (horizontalPoles s α (-T))-
      horizontalIntegral y h c T (horizontalPoles s α T)+
      verticalPoleIntegral y h s α 2 T-verticalPoleIntegral y h s α c T =
      ((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed s α c 2 (-T) T, smoothingKernel y (y+h : ℕ) h (α i)) := by
  have hbox : region c 2 (-T) T ⊆ {z : ℂ | 0 < z.re} :=
    fun _ hz => hc.trans_le (mem_reProdIm.1 hz).1.1
  have hK := smoothingKernel_right _ _ _ (Nat.cast_pos.2 hy)
    (Nat.cast_pos.2 (Nat.add_pos_left hy h)) (Nat.cast_pos.2 hh)
  have eq := weighted_pole_sum_integral s α hc₂ (neg_le_self hT)
    (isOpen_lt continuous_const continuous_re) hbox hK clearance
  have cartesian (x t : ℝ) : (x : ℂ)+(t : ℂ)*Complex.I = ⟨x,t⟩ := Complex.re_add_im ⟨x,t⟩
  simpa only [rectIntegral, cartesian, horizontalIntegral, horizontalPoles, verticalPoleIntegral,
    _root_.mul_assoc, intervalIntegral.integral_const_mul] using eq

/-- Replacing three edges and the residue sum by approximations adds the
edge errors and the residue error multiplied by the norm of its coefficient. -/
theorem norm_signed_error {A : Type*} [NonUnitalSeminormedRing A]
    {bottom top right left r sb st sr sk c : A} {eb et er ek C : ℝ}
    (eq : bottom-top+right-left = c*r)
    (hb : ‖bottom-sb‖ ≤ eb) (ht : ‖top-st‖ ≤ et) (hr : ‖right-sr‖ ≤ er)
    (hk : ‖r-sk‖ ≤ ek) (hc : ‖c‖ ≤ C) :
    ‖sb-st+sr-left-c*sk‖ ≤ eb+et+er+C*ek := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c*r) _).trans ?_
  rw [← mul_sub]
  refine add_le_add ?_ (norm_mul_le_of_le hc hk)
  rw [← eq, norm_sub_rev, sub_sub_sub_cancel_right, add_sub_add_comm, sub_sub_sub_comm]
  exact norm_add_le_of_le (norm_sub_le_of_le hb ht) hr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSignedContour
