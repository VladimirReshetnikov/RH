import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Rational functions with zero derivative at prime degree

In characteristic p, the first p−1 positive rows of a normalized
numerator vanish by triangular induction. If the numerator has
degree at most p and unit row p, the other factor in its differential
equation must vanish identically. No reducedness is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial Finset

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] {V P B : R[X]}

theorem derivative_zero_low (hp : p.Prime) (v : V.coeff 0 = 0) (one : P.coeff 0 = 1)
    (diff : derivative V * P = V * B) (i : ℕ) (hi : i < p) : V.coeff i = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact v
    | succ i =>
      have left : (derivative V * P).coeff i = V.coeff (i+1) * ((i+1 : ℕ) : R) := by
        rw [coeff_mul, sum_eq_single_of_mem (i, 0)]
        · simp [one, coeff_derivative]
        · simp
        rintro ⟨j,k⟩ hj ne
        have sum : j+k = i := mem_antidiagonal.mp hj
        have lt : j < i := by
          by_contra! eq
          exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
        rw [coeff_derivative, ih (j+1) (by omega) (by omega), zero_mul, zero_mul]
      have right : (V * B).coeff i = 0 := by
        rw [coeff_mul]
        refine sum_eq_zero ?_
        rintro ⟨j,k⟩ hj
        have sum : j+k = i := mem_antidiagonal.mp hj
        exact (congrArg (· * B.coeff k) (ih j (by omega) (by omega))).trans (zero_mul _)
      have unit : IsUnit ((i+1 : ℕ) : R) :=
        (CharP.isUnit_natCast_iff hp).mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hi)
      rw [diff, right] at left
      exact unit.mul_left_inj.mp (left.symm.trans (zero_mul _).symm)

theorem derivative_prime_shape (hp : p.Prime) (v : V.coeff 0 = 0) (one : P.coeff 0 = 1)
    (diff : derivative V * P = V * B) (degree : V.natDegree ≤ p) (top : IsUnit (V.coeff p)) :
    V = C (V.coeff p) * X^p ∧ B = 0 := by
  have shape : V = C (V.coeff p) * X^p := by
    ext i
    rw [coeff_C_mul_X_pow]
    rcases lt_trichotomy i p with lt | rfl | gt
    · simp [lt.ne, derivative_zero_low hp v one diff i lt]
    · simp
    · simp [gt.ne', coeff_eq_zero_of_natDegree_lt (degree.trans_lt gt)]
  refine ⟨shape, ?_⟩
  have zero : derivative V = 0 := by
    rw [shape, derivative_mul, derivative_C, derivative_X_pow, CharP.cast_eq_zero (R := R) p]
    simp
  rw [zero, zero_mul, shape, mul_assoc] at diff
  ext i
  have row := congrArg (fun A : R[X] => A.coeff (i+p)) diff.symm
  rw [coeff_C_mul, coeff_X_pow_mul, coeff_zero] at row
  rw [coeff_zero]
  exact top.mul_right_inj.mp (row.trans (mul_zero _).symm)

theorem derivative_constant_below_prime (hp : p.Prime) (degree : P.natDegree < p)
    (zero : derivative P = 0) : P = C (P.coeff 0) := by
  apply eq_C_of_natDegree_le_zero
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  rintro (_ | i) hi
  · exact (Nat.lt_irrefl _ hi).elim
  by_cases lt : i+1 < p
  · have unit : IsUnit ((i+1 : ℕ) : R) :=
      (CharP.isUnit_natCast_iff hp).mpr (Nat.not_dvd_of_pos_of_lt hi lt)
    apply unit.mul_left_inj.mp
    rw [Nat.cast_succ, ← coeff_derivative, zero, coeff_zero, zero_mul]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

#print axioms derivative_constant_below_prime
#print axioms derivative_zero_low
#print axioms derivative_prime_shape

end LeanProofs.IPRA.Algebra
