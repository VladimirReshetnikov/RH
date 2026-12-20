import IPRADerivations.Analysis.Complex.DerivativeEstimates
import IPRADerivations.Analysis.Complex.TaylorRectangle
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Comparing derivatives of a polynomial and an entire function -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitDerivatives

open QuarticTaylorApproximation
open LeanProofs.IPRA.Analysis.ComplexEstimates
  (norm_deriv_le_of_reciprocal_radius norm_quotient_difference_le)

/-- A bound on the full Taylor disk also pays for the first derivative
on the actual rectangle with a factor of 256. -/
theorem derivative_error_of_entire_disk_approximation (J : ℕ) {L : ℂ → ℂ}
    (hL : Differentiable ℂ L)
    (P : Polynomial ℂ) {ε : ℝ}
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-L z‖ ≤ ε)
    {z : ℂ} (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4)
    (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖P.derivative.eval z-deriv L z‖ ≤ 256*ε := by
  rw [← ((P.hasDerivAt z).sub (hL z).hasDerivAt).deriv]
  refine norm_deriv_le_of_reciprocal_radius (P.differentiable.sub hL) (by norm_num) ?_
  intro w hw
  apply happrox
  refine (norm_sub_le_norm_sub_add_norm_sub w z (anchor J : ℂ)).trans ?_
  linarith only [hw,mem_inner_disk_margin_of_rectangle J hleft hright hheight]

/-- Transfer a positive margin and a derivative bound for an entire function
to logarithmic derivative comparison on the same rectangle. -/
theorem log_derivative_error_of_entire_disk_approximation (J : ℕ) {L : ℂ → ℂ}
    (hL : Differentiable ℂ L) (P : Polynomial ℂ) {μ ε B : ℝ}
    (hμ : 0 < μ) (hsmall : ε ≤ μ/2)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J → ‖P.eval z-L z‖ ≤ ε)
    {z : ℂ} (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8)
    (hlo : μ ≤ ‖L z‖) (hB : ‖deriv L z‖ ≤ B) :
    μ/2 ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv L z/L z‖ ≤ 512*ε/μ+2*B*ε/μ^2 := by
  have hv := happrox z (mem_inner_disk_of_rectangle J hleft hright hheight)
  have hd := derivative_error_of_entire_disk_approximation J hL P happrox hleft hright hheight
  have hnorm := norm_sub_norm_le (L z) (P.eval z)
  rw [norm_sub_rev] at hnorm
  have hp : μ/2 ≤ ‖P.eval z‖ := by linarith only [hnorm,hlo,hv,hsmall]
  exact ⟨hp, (norm_quotient_difference_le _ _ _ _ hμ hp hlo hv hd hB).trans_eq (by ring)⟩

/-- A lower bound of `1/(2D)` on the box leaves `1/(4D)` for the approximating
polynomial. The logarithmic derivative error is linear in the value error. -/
theorem log_derivative_error_of_box_margin {J L H D : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hD : 0 < D) (hHJ : H ≤ J+8)
    (P : Polynomial ℂ) {ε B : ℝ} (hε : ε ≤ 1/(4*(D : ℝ)))
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J → ‖P.eval z-f z‖ ≤ ε)
    {z : ℂ} (hz : ComplexQuarticBoxCover.InBox L H z)
    (hlo : 1/(2*(D : ℝ)) ≤ ‖f z‖) (hB : ‖deriv f z‖ ≤ B) :
    1/(4*(D : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv f z/f z‖ ≤
        (1024*(D : ℝ)+8*(D : ℝ)^2*B)*ε := by
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.2 hD
  have hhalf : (1 : ℝ)/(2*(D : ℝ))/2 = 1/(4*(D : ℝ)) := by ring
  obtain ⟨hP,hcomp⟩ := log_derivative_error_of_entire_disk_approximation J hf P
    (show 0 < (1 : ℝ)/(2*(D : ℝ)) by positivity) (by rwa [hhalf])
    happrox hz.re_lower hz.2.1 (hz.height hHJ) hlo hB
  rw [hhalf] at hP
  refine ⟨hP,hcomp.trans_eq ?_⟩
  field_simp
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitDerivatives
