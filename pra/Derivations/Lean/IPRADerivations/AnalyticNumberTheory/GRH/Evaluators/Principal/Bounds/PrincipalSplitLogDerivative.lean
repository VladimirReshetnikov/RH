import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightBoxGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticSplitLogDerivative

/-!
# Principal logarithmic derivative on the finite certified right box

The actual regularized function and a polynomial evaluated on the
original Taylor disk share the positive denominator margin supplied by
the finite principal mesh.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSplitLogDerivative

open DirichletCharacter Polynomial
open QuarticTaylorApproximation (anchor innerRadius)
open QuarticSplitDerivatives (log_derivative_error_of_entire_disk_approximation)
open PrincipalApproximantBounds (derivativeCap norm_principal_derivative_le)
open PrincipalRightBoxGrid (GridCertified principal_box_margin)
open ComplexQuarticBoxCover (InBox left)

theorem log_derivative_error_of_disk_approximation (q J : ℕ) [NeZero q]
    (P : Polynomial ℂ) {μ ε : ℝ} (hμ : 0 < μ) (hsmall : ε ≤ μ/2)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-LFunctionTrivChar₁ q z‖ ≤ ε)
    {z : ℂ} (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4)
    (hheight : |z.im| ≤ (J : ℝ)+8) (hlo : μ ≤ ‖LFunctionTrivChar₁ q z‖) :
    μ/2 ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv (LFunctionTrivChar₁ q) z/LFunctionTrivChar₁ q z‖ ≤
        512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2 :=
  log_derivative_error_of_entire_disk_approximation J (differentiable_LFunctionTrivChar₁ q)
    P hμ hsmall happrox hleft hright hheight hlo (norm_principal_derivative_le q J hleft hright hheight)

/-- The actual principal comparison from a lower margin on the right box. -/
theorem log_derivative_error_of_box_margin (q J L H D : ℕ) [NeZero q]
    (hD : 0 < D) (hHJ : H ≤ J+8)
    (P : Polynomial ℂ) {ε : ℝ} (hε : ε ≤ 1/(4*(D : ℝ)))
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-LFunctionTrivChar₁ q z‖ ≤ ε) {z : ℂ} (hz : InBox L H z)
    (hlo : 1/(2*(D : ℝ)) ≤ ‖LFunctionTrivChar₁ q z‖) :
    1/(4*(D : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv (LFunctionTrivChar₁ q) z/LFunctionTrivChar₁ q z‖ ≤
        (1024*(D : ℝ)+8*(D : ℝ)^2*(derivativeCap q J : ℝ))*ε := by
  have hD₀ : 0 < (D : ℝ) := Nat.cast_pos.2 hD
  have hμ : 0 < (1 : ℝ)/(2*(D : ℝ)) := by positivity
  have hhalf : (1 : ℝ)/(2*(D : ℝ))/2 = 1/(4*(D : ℝ)) := by ring
  have hleft : 1/32 ≤ z.re := by
    have h₀ : (0 : ℝ) ≤ 1/(16*(L : ℝ)) := by positivity
    have h₁ := hz.1
    unfold left at h₁
    linarith only [h₀,h₁]
  have hheight : |z.im| ≤ (J : ℝ)+8 := hz.2.2.trans (by exact_mod_cast hHJ)
  obtain ⟨hP,hcomp⟩ := log_derivative_error_of_disk_approximation q J P hμ
    (by rwa [hhalf]) happrox hleft hz.2.1 hheight hlo
  rw [hhalf] at hP
  refine ⟨hP,hcomp.trans_eq ?_⟩
  field_simp [hD₀.ne']
  ring

/-- The perturbation pays the actual principal comparison throughout
the finite certified right box. -/
theorem log_derivative_error_of_certified_box (q J L H D : ℕ) [NeZero q]
    (hL : 0 < L) (hD : 0 < D) (hHJ : H ≤ J+8) (hc : GridCertified q L H D)
    (P : Polynomial ℂ) {ε : ℝ} (hε : ε ≤ 1/(4*(D : ℝ)))
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-LFunctionTrivChar₁ q z‖ ≤ ε) {z : ℂ} (hz : InBox L H z) :
    1/(4*(D : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv (LFunctionTrivChar₁ q) z/LFunctionTrivChar₁ q z‖ ≤
        (1024*(D : ℝ)+8*(D : ℝ)^2*(derivativeCap q J : ℝ))*ε :=
  log_derivative_error_of_box_margin q J L H D hD hHJ P hε happrox hz
    (principal_box_margin q L H D hL hD hc hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSplitLogDerivative
