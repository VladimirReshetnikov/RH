import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Finite Euler products on the closed right half-plane

For weights of norm at most one, an individual factor costs at most two.
Over the prime divisors of a modulus their product costs at most the modulus.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EulerFactorBounds

open scoped BigOperators

theorem norm_euler_factor_le_two {p : ℕ} (hp : 0 < p) {w z : ℂ}
    (hw : ‖w‖ ≤ 1) (hz : 0 ≤ z.re) :
    ‖1 - w * (p : ℂ)^(-z)‖ ≤ 2 := by
  have hpow : ‖(p : ℂ)^(-z)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (neg_nonpos.mpr hz)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_one]
  exact (add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hw).trans hpow)).trans_eq (by norm_num)

theorem norm_euler_product_le (q : ℕ) [NeZero q] (w : ℕ → ℂ) (hw : ∀ p, ‖w p‖ ≤ 1)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖∏ p ∈ q.primeFactors, (1 - w p * (p : ℂ)^(-z))‖ ≤ (q : ℝ) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      exact (norm_euler_factor_le_two hprime.pos (hw p) hz).trans (by exact_mod_cast hprime.two_le)
    _ ≤ _ := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EulerFactorBounds
