import IPRADerivations.AnalyticNumberTheory.Zeta.OneSidedPrincipalEulerFactors
import IPRADerivations.AnalyticNumberTheory.Zeta.NonprincipalApproximantDiskBounds
import IPRADerivations.AnalyticNumberTheory.Zeta.EulerFactorBounds

/-!
# Principal center and imprimitive norm bounds
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRegularizedFactors

open Complex DirichletCharacter
open OneSidedPrincipalEulerFactors (principalEulerFactor regularized_principal_euler_factors)
open NonprincipalApproximantDiskBounds (norm_at_two_character)
open scoped BigOperators

/-- The exact regularized principal function has the same uniform disk
center margin for every positive modulus. -/
theorem norm_principal_at_two (q : ℕ) [NeZero q] {z : ℂ} (hz : z.re = 2) :
    1/4 ≤ ‖LFunctionTrivChar₁ q z‖ := by
  have hRe : (z-1).re = 1 := by rw [sub_re, one_re, hz]; norm_num
  have hz' : z ≠ 1 := fun he => by rw [he, sub_self, zero_re] at hRe; norm_num at hRe
  rw [LFunctionTrivChar₁, Function.update_of_ne hz', norm_mul]
  have h1 : 1 ≤ ‖z-1‖ := by simpa [hRe] using abs_re_le_norm (z-1)
  exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans'
    (norm_at_two_character (1 : DirichletCharacter ℂ q) hz)

/-- The whole imprimitive Euler product costs at most the modulus on the
right of the imaginary axis. -/
theorem norm_principal_factor_product_le (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    ‖∏ p ∈ q.primeFactors, principalEulerFactor p z‖ ≤ (q : ℝ) := by
  simpa only [principalEulerFactor, one_mul] using
    EulerFactorBounds.norm_euler_product_le q (fun _ => 1) (fun _ => norm_one.le) hz.le

/-- A bound on the single zeta principal regularization transfers to
every imprimitive principal factor without changing its geometry. -/
theorem norm_regularized_principal_le (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    ‖LFunctionTrivChar₁ q z‖ ≤ (q : ℝ)*‖LFunctionTrivChar₁ 1 z‖ := by
  rw [regularized_principal_euler_factors q z,norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_principal_factor_product_le q hz) (norm_nonneg _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRegularizedFactors
