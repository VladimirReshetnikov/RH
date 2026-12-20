import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalComparison
import IPRADerivations.AnalyticNumberTheory.Zeta.DirichletTaylorComparison

/-! # Comparing a split polynomial with a Dirichlet logarithmic derivative on a horizontal edge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourEulerComparison

open Set DirichletCharacter
open LeanProofs.IPRA.Analysis.Complex.CoordinateLines (continuous_horizontal_line)
open LeanProofs.IPRA.Analysis.ComplexEstimates (norm_quotient_difference_le)
open OneSidedSplitPolynomial (splitPolynomial split_logDeriv_of_eval_ne_zero)
open RetainedHorizontalContourPoleQuadrature (kernelCap)
open QuarticTaylorApproximation (anchor innerRadius mem_inner_disk_of_rectangle)
open QuarticSplitDerivatives (derivative_error_of_entire_disk_approximation)
open QuarticSplitLogDerivative (derivativeCap norm_nonprincipal_derivative_le
  log_derivative_error_of_nonprincipal_disk_approximation)

/-- The analytic logarithmic derivative on the same horizontal line. -/
noncomputable def horizontalLogDerivative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  deriv χ.LFunction ⟨x,t⟩/χ.LFunction ⟨x,t⟩

/-- On an edge inside the value/derivative domain, combine the actual
polynomial and analytic margins. These already exclude roots on the
segment, even when a root elsewhere has the same height. -/
theorem horizontal_comparison_of_margins {q : ℕ} [NeZero q] {ι : Type*}
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J y h : ℕ)
    (s : Finset ι) (α : ι → ℂ) (lead : ℂ)
    (hy : 0 < y) (hh : 0 < h) (c t μ ε : ℝ)
    (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0) (htJ : |t| ≤ (J : ℝ)+8)
    (hμ : 0 < μ)
    (hP : ∀ x ∈ Icc c 2, μ/2 ≤ ‖(splitPolynomial s α lead).eval ⟨x,t⟩‖)
    (hF : ∀ x ∈ Icc c 2, μ ≤ ‖χ.LFunction ⟨x,t⟩‖)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤ ε) :
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2) := by
  let P := splitPolynomial s α lead
  let z := fun x : ℝ => (⟨x,t⟩ : ℂ)
  have hL := differentiable_LFunction hχ
  have hz := continuous_horizontal_line t
  have hf : ContinuousOn (horizontalLogDerivative χ t) (Icc c 2) :=
    (hL.deriv.continuous.comp hz).continuousOn.div
      (hL.continuous.comp hz).continuousOn fun x hx => norm_pos_iff.1 (hμ.trans_le (hF x hx))
  have hne (x : ℝ) (hx : x ∈ Icc c 2) : P.eval (z x) ≠ 0 :=
    norm_pos_iff.1 ((half_pos hμ).trans_le (hP x hx))
  have poles (x : ℝ) (hx : x ∈ Icc c 2) :
      horizontalPoles s α t x = P.derivative.eval (z x)/P.eval (z x) := by
    have hlog := split_logDeriv_of_eval_ne_zero (hne x hx)
    rw [logDeriv_apply, Polynomial.deriv] at hlog
    exact hlog.symm
  have hp : ContinuousOn (horizontalPoles s α t) (Icc c 2) :=
    ((P.derivative.continuous.comp hz).continuousOn.div
      (P.continuous.comp hz).continuousOn hne).congr (fun x hx => poles x hx)
  refine norm_horizontalIntegral_sub_le hy hh ((by norm_num : (0 : ℝ) < 1/32).trans_le hc₀)
    hc₂ ht₀ hp hf ?_
  intro x hx
  rw [poles x hx]
  have hx₀ : 1/32 ≤ (z x).re := hc₀.trans hx.1
  have hx₄ : (z x).re ≤ 4 := hx.2.trans (by norm_num)
  exact (norm_quotient_difference_le _ _ _ _ hμ (hP x hx) (hF x hx)
    (happrox (z x) (mem_inner_disk_of_rectangle J hx₀ hx₄ htJ))
    (derivative_error_of_entire_disk_approximation J hL P happrox hx₀ hx₄ htJ)
    (norm_nonprincipal_derivative_le χ hχ J hx₀ hx₄ htJ)).trans_eq (by ring)

/-- The analytic margin follows from the returned polynomial's actual
clearance if the disk error is smaller than the product lower bound.
The remaining L-function margin is the difference of the two quantities. -/
theorem horizontal_comparison_of_clearance_payment {q : ℕ} [NeZero q] {ι : Type*}
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J y h : ℕ)
    (s : Finset ι) (α : ι → ℂ) (lead : ℂ)
    (hy : 0 < y) (hh : 0 < h) (c t η ε : ℝ)
    (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0) (htJ : |t| ≤ (J : ℝ)+8)
    (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |t-(α i).im|) (hε : 0 ≤ ε)
    (hpay : ε < ‖lead‖*η^s.card)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤ ε) :
    let μ := ‖lead‖*η^s.card-ε
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2) := by
  intro μ
  have hμ : 0 < μ := sub_pos.2 hpay
  have hp (x : ℝ) := split_lower_of_clearance s α lead t η x hη.le hsep
  refine horizontal_comparison_of_margins χ hχ J y h s α lead hy hh c t μ ε
    hc₀ hc₂ ht₀ htJ hμ
    (fun x _ => (half_le_self hμ.le).trans ((sub_le_self _ hε).trans (hp x)))
    (fun x hx => ?_) happrox
  let z : ℂ := ⟨x,t⟩
  have hval := happrox z (mem_inner_disk_of_rectangle J (hc₀.trans hx.1) (hx.2.trans (by norm_num)) htJ)
  exact (sub_le_sub_right (hp x) ε).trans (sub_le_comm.2 ((norm_sub_norm_le _ _).trans hval))

/-- A separate analytic margin pays both denominators if the disk
approximation error is at most half the margin. -/
theorem horizontal_comparison_of_analytic_margin {q : ℕ} [NeZero q] {ι : Type*}
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J y h : ℕ)
    (s : Finset ι) (α : ι → ℂ) (lead : ℂ)
    (hy : 0 < y) (hh : 0 < h) (c t μ ε : ℝ)
    (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0) (htJ : |t| ≤ (J : ℝ)+8)
    (hμ : 0 < μ) (hsmall : ε ≤ μ/2)
    (hF : ∀ x ∈ Icc c 2, μ ≤ ‖χ.LFunction ⟨x,t⟩‖)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤ ε) :
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2) := by
  refine horizontal_comparison_of_margins χ hχ J y h s α lead hy hh c t μ ε
    hc₀ hc₂ ht₀ htJ hμ (fun x hx => ?_) hF happrox
  exact (log_derivative_error_of_nonprincipal_disk_approximation χ hχ J (splitPolynomial s α lead)
    hμ hsmall happrox (z := ⟨x,t⟩) (hc₀.trans hx.1) (hx.2.trans (by norm_num)) htJ (hF x hx)).1

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourEulerComparison
