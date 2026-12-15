import IPRADerivations.Algebra.DividedPowers.ScalarSquareExtension
import IPRADerivations.Algebra.DividedPowers.SepticInternalTests
import IPRADerivations.Algebra.NegativeSevenResidue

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
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime not_dvd_num)
open LeanProofs.IPRA.PTm (num)
open TableRing Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_scale (c : TableContext Γ) {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (k a h : PTm n) (hq : c.q = pw (num p₀) k) (hk : Γ ⊢[PRAAx] le one k)
    (root : constantTable c a ^ 4 = 63)
    (weight : Γ ⊢[PRAAx] septicWeightEquation (num p₀) k c.F c.R c.S a h) :
    ∃ z : PTm n, FixedCoefficient c z ∧ constantTable c z ^ 4 = 28 ∧
      constantTable c z ^ 2 * constantTable c a ^ 2 = -42 ∧
      constantTable c z ^ 2 * constantTable c h = 2 * tableScalar c (num p₀) := by
  haveI : Fact p₀.Prime := ⟨hp⟩
  obtain ⟨mod4, ns⟩ := nonsquare_neg_seven_one.mpr residue
  have large : 3 < p₀ := by omega
  let p : PTm n := num p₀
  let j := primePowerInverse p k (num 3)
  let K := coeffScale c.q c.F j (coeffPower c.q c.F c.R c.S a two)
  have inv : Γ ⊢[PRAAx] rem (j * num 3) c.q ≐ one := by
    rw [hq]
    exact prime_power_inverse p k _ (num_prime hp) hk
      (.impI (not_dvd_num 3 p₀ hp.pos (by rw [Nat.mod_eq_of_lt large]; decide) (.eqRefl _) .hyp0))
  have unit := table_scalar_inverse c _ _ inv
  rw [table_scalar_num] at unit
  norm_num at unit
  have alg : constantTable c K ^ 2 = 7 ∧ constantTable c a ^ 2 = 3 * constantTable c K := by
    unfold K
    rw [constant_table_scale, constant_table_power_two]
    have r := RationalMap.septic_of_fourth_root _ _ root unit
    exact ⟨r.1, r.2.1⟩
  have sign : IsSquare (-1 : ZMod p₀) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have nonsq : ¬ IsSquare ((7 : ℤ) : ZMod p₀) := by
    intro e
    apply ns
    simpa using sign.mul e
  have small (m : ℕ) (hm : 0 < m) (lb : m < p₀) : (m : ZMod p₀) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hm lb)
  have two' : (2 : ZMod p₀) ≠ 0 := by simpa using small 2 (by decide) (by omega)
  have three : ((3 : ℤ) : ZMod p₀) ≠ 0 := by simpa using small 3 (by decide) large
  obtain ⟨w, fixed, scale⟩ := square_ratio_extension c hp hq hk two' three
    (b := -2) (by simpa using two') nonsq K (by simpa using alg.1)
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
      have hu := table_unit_of_coprime c hp hq hk (j := 7)
        (mt (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by omega))
      simpa using hu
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
