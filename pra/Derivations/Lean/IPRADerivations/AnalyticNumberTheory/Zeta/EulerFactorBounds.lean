import IPRADerivations.Analysis.Inequalities.NormedProducts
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

/-- The factor two per prime is covered by the modulus. -/
theorem two_pow_card_primeFactors_le {q : ℕ} (hq : 0 < q) :
    2 ^ q.primeFactors.card ≤ q := calc
  _ ≤ ∏ p ∈ q.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
  _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

theorem norm_euler_product_le (q : ℕ) [NeZero q] (w : ℕ → ℂ) (hw : ∀ p, ‖w p‖ ≤ 1)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖∏ p ∈ q.primeFactors, (1 - w p * (p : ℂ)^(-z))‖ ≤ (q : ℝ) := by
  refine (LeanProofs.IPRA.Analysis.NormedRingEstimates.norm_product_le q.primeFactors
    (fun p => 1 - w p * (p : ℂ)^(-z)) (U := 2) fun p hp =>
      norm_euler_factor_le_two (Nat.prime_of_mem_primeFactors hp).pos (hw p) hz).trans ?_
  exact_mod_cast two_pow_card_primeFactors_le (NeZero.pos q)

/-- On the strip starting at real part one eighth, a local sample
of the Dirichlet series has at least one sixteenth of slack. -/
theorem norm_local_term_le {p : ℕ} (hp : 1 < p) {w z : ℂ} (hw : ‖w‖ ≤ 1)
    (hz : (1/8 : ℝ) ≤ z.re) :
    ‖w * (p : ℂ)^(-z)‖ ≤ 15/16 := by
  have two_le_p : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp
  have two_power : (2 : ℝ)^(-(1 / 8) : ℝ) ≤ 15 / 16 := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num)
    calc
      ((2 : ℝ)^(-(1 / 8) : ℝ))^8 = (2 : ℝ)^(-1 : ℝ) := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]; norm_num
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hp), Complex.neg_re]
  refine (mul_le_of_le_one_left (by positivity) hw).trans ?_
  exact ((Real.rpow_le_rpow_left_iff hp₁).2 (neg_le_neg hz)).trans
    ((Real.rpow_le_rpow_of_nonpos (by norm_num) two_le_p (by norm_num)).trans two_power)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EulerFactorBounds
