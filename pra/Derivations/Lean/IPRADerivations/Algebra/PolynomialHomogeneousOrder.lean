import IPRADerivations.Algebra.PolynomialHomogeneousRows
import Mathlib.Algebra.Polynomial.Div

/-! # Lowest possible coefficient of a homogeneous substitution

The outer polynomial vanishes through order m−1 and the inner
numerator through order k−1. The inner denominator and the extra
factor used in a cross product have constant coefficient one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial Finset

variable {R : Type*} [CommRing R] {V U W B : R[X]} {m k d : ℕ}

theorem homogeneousSubst_first (range : m ≤ d) (pos : 0 < k)
    (outer : X^m ∣ V) (inner : X^k ∣ U)
    (w : W.coeff 0 = 1) (b : B.coeff 0 = 1) :
    (homogeneousSubst V U W d * B).coeff (k*m) = V.coeff m * U.coeff k ^ m := by
  obtain ⟨T, rfl⟩ := inner
  rw [homogeneousSubst, sum_mul, finsetSum_coeff, sum_eq_single_of_mem m
    (mem_range.mpr (Nat.lt_succ_of_le range))]
  · have shift (A : R[X]) (i : ℕ) : (X^i * A).coeff i = A.coeff 0 := by
      simpa using coeff_X_pow_mul A i 0
    rw [shift, mul_pow, ← pow_mul]
    rw [show C (V.coeff m) * (X^(k*m) * T^m) * W^(d-m) * B =
        X^(k*m) * (C (V.coeff m) * T^m * W^(d-m) * B) by ring]
    rw [shift]
    simp only [mul_coeff_zero, coeff_C_zero, pow_coeff_zero, w, b, one_pow, mul_one]
  intro i _ ne
  rcases ne.lt_or_gt with lt | gt
  · rw [X_pow_dvd_iff.mp outer i lt, map_zero, zero_mul, zero_mul, zero_mul, coeff_zero]
  rw [mul_pow, ← pow_mul]
  refine (X_pow_dvd_iff (n := k*i)).mp ?_ _ (Nat.mul_lt_mul_of_pos_left gt pos)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _

#print axioms homogeneousSubst_first

end LeanProofs.IPRA.Algebra
