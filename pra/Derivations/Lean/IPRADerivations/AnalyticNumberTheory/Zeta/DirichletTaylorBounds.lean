import IPRADerivations.Analysis.Complex.RoundedTaylorApproximation
import IPRADerivations.AnalyticNumberTheory.Zeta.NonprincipalApproximantDiskBounds

/-! # Taylor bounds for nonprincipal Dirichlet characters -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation

open Metric FiniteCauchyApproximation

theorem norm_on_outer_disk {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J : ℕ)
    {z : ℂ} (hz : z ∈ closedBall (anchor J : ℂ) (outerRadius J)) :
    ‖χ.LFunction z‖ ≤ (magnitude q J : ℝ) := by
  let a : ℝ := anchor J
  obtain ⟨hzre,hzn⟩ := outer_disk_bounds J hz
  have hbound := NonprincipalApproximantDiskBounds.norm_on_positive_half_plane χ hχ
    (by norm_num : (0 : ℝ) < 1/128) hzre hzn
  refine hbound.trans (le_magnitude q J ?_)
  change 1+2*a/(1/128) ≤ 2048*(a+1)^2
  norm_num [div_eq_mul_inv]
  nlinarith only [show 0 ≤ a from Nat.cast_nonneg _, sq_nonneg a]

theorem nonprincipal_cauchy_coefficient_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J j : ℕ) :
    ‖coefficient χ.LFunction (anchor J : ℂ) (outerRadius J) j‖ ≤
      (magnitude q J : ℝ) :=
  coefficient_norm_le q J j (fun _ hz => norm_on_outer_disk χ hχ J hz)

/-- Uniform truncation error before rounding or evaluating the coefficients. -/
theorem nonprincipal_unrounded_approximant_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J k : ℕ) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖χ.LFunction z-
      (shifted (coefficient χ.LFunction (anchor J : ℂ) (outerRadius J))
        (anchor J : ℂ) (terms q J k)).eval z‖ ≤ (1/2 : ℝ)^k/2 :=
  truncation_error q J k (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    (fun _ hw => norm_on_outer_disk χ hχ J hw) hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation
