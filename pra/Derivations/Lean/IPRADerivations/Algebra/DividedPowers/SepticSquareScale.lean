import IPRADerivations.Algebra.DividedPowers.ScalarSquareClass
import IPRADerivations.Algebra.DividedPowers.SepticInternalTests

/-! # A change of scale inside the quartic algebra

With a² = 3K and K² = 7, choose w with 3w² = −2 and put z = wa.
Then z² = −2K. This turns the linear term into −42 and changes the
quadratic numerator h to 2p at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.PTm (num)
open TableRing Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_scale (c : TableContext Γ) (p k a h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (ns : Γ ⊢[PRAAx] noRoot p (num 7))
    (hq : c.q = pw p k) (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one c.N)
    (root : constantTable c a ^ 4 = 63)
    (weight : Γ ⊢[PRAAx] septicWeightEquation p k c.F c.R c.S a h) :
    ∃ z : PTm n, FixedCoefficient c z ∧ constantTable c z ^ 4 = 28 ∧
      constantTable c z ^ 2 * constantTable c a ^ 2 = -42 ∧
      constantTable c z ^ 2 * constantTable c h = 2 * tableScalar c p := by
  have large := (quarter_prime_bounds p hp mod4).andE₂
  have three := not_dvd_of_lt (num_le (a := 1) (b := 3) (by decide)) large
  have two' := not_dvd_of_lt (num_le (a := 1) (b := 2) (by decide)) (le_of_lt large)
  let j := primePowerInverse p k (num 3)
  let K := coeffScale c.q c.F j (coeffPower c.q c.F c.R c.S a two)
  have inv : Γ ⊢[PRAAx] rem (j * num 3) c.q ≐ one := by
    rw [hq]
    exact prime_power_inverse p k _ hp hk three
  have unit := table_scalar_inverse c _ _ inv
  rw [table_scalar_num] at unit
  norm_num at unit
  have alg : constantTable c K ^ 2 = 7 ∧ constantTable c a ^ 2 = 3 * constantTable c K := by
    unfold K
    rw [constant_table_scale, constant_table_power_two]
    have r := RationalMap.septic_of_fourth_root _ _ root unit
    exact ⟨r.1, r.2.1⟩
  have sq7 : RepresentedSquare c (tableScalar c (num 7)) := by
    refine ⟨K, (FixedCoefficient.power c a two).scale j, ?_⟩
    rw [alg.1, table_scalar_num]
    norm_num
  obtain ⟨w, fixed, scale⟩ := sq7.negative_ratio hp mod4 hq hk hn ns three two'
  rw [table_scalar_num, table_scalar_num] at scale
  norm_num at scale
  let z := coeffMul c.q c.F c.R c.S w a
  have sq : constantTable c z ^ 2 = -(2 * constantTable c K) := by
    unfold z
    rw [constant_table_mul, mul_pow, alg.2]
    linear_combination constantTable c K * scale
  refine ⟨z, fixed.mul a, ?_, ?_, ?_⟩
  · rw [show 4 = 2*2 by decide, pow_mul, sq, neg_sq, mul_pow, alg.1]
    norm_num
  · rw [sq, alg.2]
    linear_combination -6 * alg.1
  · have h7 : IsUnit (7 : Carrier c) := by
      have seven := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) ns
      have inv7 := prime_power_inverse p k _ hp hk seven
      rw [← hq] at inv7
      have hu := table_scalar_inverse c _ _ inv7
      rw [table_scalar_num] at hu
      exact isUnit_iff_exists_inv.mpr ⟨_, by simpa using hu⟩
    have eq : Γ ⊢[PRAAx] coeffScale c.q c.F (num 7) h ≐
        coeffScale c.q c.F (pred c.q) (coeffScale c.q c.F p K) := by
      unfold K
      rw [hq]
      exact weight
    have slope := (constant_table_congr c eq).trans (of_table_const_neg c _)
    change constantTable c (coeffScale c.q c.F (num 7) h) =
      -constantTable c (coeffScale c.q c.F p K) at slope
    rw [constant_table_scale, constant_table_scale, table_scalar_num] at slope
    norm_num at slope
    rw [sq]
    apply h7.mul_right_cancel
    linear_combination -2 * constantTable c K * slope + 2 * tableScalar c p * alg.1

#print axioms septic_square_scale

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
