import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPrincipalEulerFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalApproximantDiskBounds
import Mathlib.Data.Nat.Factorization.Basic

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
  rw [norm_prod]
  have hprod : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ q :=
    Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q))
  refine _root_.le_trans ?_ (by simpa only [Nat.cast_prod] using hprod)
  gcongr with p hp
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : ‖(p : ℂ) ^ (-z)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp₁),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp₁ (neg_lt_zero.2 hz)
  exact (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)

/-- A bound on the single zeta principal regularization transfers to
every imprimitive principal factor without changing its geometry. -/
theorem norm_regularized_principal_le (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    ‖LFunctionTrivChar₁ q z‖ ≤ (q : ℝ)*‖LFunctionTrivChar₁ 1 z‖ := by
  rw [regularized_principal_euler_factors q z,norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_principal_factor_product_le q hz) (norm_nonneg _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRegularizedFactors
