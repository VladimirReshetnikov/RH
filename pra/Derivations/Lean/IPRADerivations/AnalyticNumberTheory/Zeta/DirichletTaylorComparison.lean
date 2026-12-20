import IPRADerivations.Analysis.Complex.TaylorDerivativeComparison
import IPRADerivations.AnalyticNumberTheory.Zeta.NonprincipalApproximantDiskBounds
import Mathlib.Data.Nat.Log

/-! # Perturbation bounds for nonprincipal Dirichlet logarithmic derivatives -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitLogDerivative

open QuarticTaylorApproximation QuarticSplitDerivatives
open LeanProofs.IPRA.Analysis.ComplexEstimates (norm_deriv_le_of_rectangle)

/-- A derivative cap on the full original rectangle. -/
def derivativeCap (q J : ℕ) : ℕ := 256*q*(1+128*(J+14))

theorem norm_nonprincipal_derivative_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J : ℕ) {z : ℂ}
    (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖deriv χ.LFunction z‖ ≤ (derivativeCap q J : ℝ) := by
  have hc := norm_deriv_le_of_rectangle (DirichletCharacter.differentiable_LFunction hχ)
    hleft hright hheight (fun _ hw hn =>
      NonprincipalApproximantDiskBounds.norm_on_positive_half_plane χ hχ
        (by norm_num : (0 : ℝ) < 1/128) hw hn)
  refine hc.trans_eq ?_
  unfold derivativeCap
  push_cast
  ring

/-- A single value-error bound controls the logarithmic derivative on
the contour wherever the nonprincipal Dirichlet function has a positive margin. -/
theorem log_derivative_error_of_nonprincipal_disk_approximation {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J : ℕ) (P : Polynomial ℂ) {μ ε : ℝ}
    (hμ : 0 < μ) (hsmall : ε ≤ μ/2)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-χ.LFunction z‖ ≤ ε)
    {z : ℂ} (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4)
    (hheight : |z.im| ≤ (J : ℝ)+8)
    (hlo : μ ≤ ‖χ.LFunction z‖) :
    μ/2 ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv χ.LFunction z/
        χ.LFunction z‖ ≤
      512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2 :=
  log_derivative_error_of_entire_disk_approximation J (DirichletCharacter.differentiable_LFunction hχ)
    P hμ hsmall happrox hleft hright hheight hlo
    (norm_nonprincipal_derivative_le χ hχ J hleft hright hheight)

/-- Apply the same box estimate to any nonprincipal Dirichlet character. -/
theorem log_derivative_error_of_nonprincipal_box {q J L H D : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hD : 0 < D) (hHJ : H ≤ J+8)
    (P : Polynomial ℂ) {ε : ℝ} (hε : ε ≤ 1/(4*(D : ℝ)))
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J → ‖P.eval z-χ.LFunction z‖ ≤ ε)
    {z : ℂ} (hz : ComplexQuarticBoxCover.InBox L H z)
    (hlo : 1/(2*(D : ℝ)) ≤ ‖χ.LFunction z‖) :
    1/(4*(D : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv χ.LFunction z/χ.LFunction z‖ ≤
        (1024*(D : ℝ)+8*(D : ℝ)^2*(derivativeCap q J : ℝ))*ε :=
  log_derivative_error_of_box_margin (DirichletCharacter.differentiable_LFunction hχ)
    hD hHJ P hε happrox hz hlo (norm_nonprincipal_derivative_le χ hχ J hz.re_lower hz.2.1 (hz.height hHJ))

/-- Lipschitz coefficient for the split logarithmic derivative on the certified box. -/
def comparisonCost (q J D : ℕ) : ℕ := 1024*D+8*D^2*derivativeCap q J

/-- Working precision that pays the right-side comparison and the left-side
value margin at once. -/
def comparisonPrecision (q J D k : ℕ) : ℕ :=
  k+3+(Nat.log 2 (4*D+comparisonCost q J D)).succ

theorem comparison_payment (q J D k : ℕ) (hD : 0 < D) :
    let e := comparisonPrecision q J D k
    (1/2 : ℝ)^e ≤ 1/(4*(D : ℝ)) ∧
    (comparisonCost q J D : ℝ)*(1/2 : ℝ)^e ≤ (1/2 : ℝ)^k := by
  let e := comparisonPrecision q J D k
  let l := (Nat.log 2 (4*D+comparisonCost q J D)).succ
  let A := 4*D+comparisonCost q J D
  have hA : (A : ℝ) ≤ (2 : ℝ)^l := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) A).le
  have hpow : (1/2 : ℝ)^e ≤ (1/2 : ℝ)^k/(2 : ℝ)^l := by
    change (1/2 : ℝ)^(k+3+l) ≤ _
    rw [pow_add, show (1/2 : ℝ)^l = ((2 : ℝ)^l)⁻¹ by simp only [one_div,inv_pow],
      ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have ha : (0 : ℝ) ≤ (comparisonCost q J D : ℝ) := by positivity
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hDle : 4*(D : ℝ) ≤ (A : ℝ) := by
    have h : 4*D ≤ A := Nat.le_add_right _ _
    exact_mod_cast h
  have hCost : (comparisonCost q J D : ℝ) ≤ (A : ℝ) := by
    have h : comparisonCost q J D ≤ A := Nat.le_add_left _ _
    exact_mod_cast h
  refine ⟨hpow.trans ?_, (mul_le_mul_of_nonneg_left hpow ha).trans ?_⟩
  · exact (div_le_div_of_nonneg_right
      (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (hDle.trans hA))
  · rw [← mul_div_assoc]
    refine (div_le_iff₀ (by positivity : (0 : ℝ) < 2^l)).2 ?_
    exact (mul_le_mul_of_nonneg_right (hCost.trans hA) (by positivity)).trans_eq
      (_root_.mul_comm _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitLogDerivative
