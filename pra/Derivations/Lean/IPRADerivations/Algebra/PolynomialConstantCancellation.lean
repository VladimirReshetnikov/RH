import Mathlib.Algebra.Polynomial.Coeff

/-! # Cancelling a polynomial with invertible constant coefficient

Reading coefficients from low to high works even if the leading
coefficient is a zero divisor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial Finset

variable {R : Type*} [CommRing R] {P Q A B : R[X]}

theorem zero_of_mul_of_unit_constant (unit : IsUnit (P.coeff 0)) (eq : P * Q = 0) :
    Q = 0 := by
  ext n
  rw [coeff_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have row : (P * Q).coeff n = P.coeff 0 * Q.coeff n := by
      rw [coeff_mul, Finset.sum_eq_single_of_mem (0, n)]
      · simp
      rintro ⟨i, j⟩ hij ne
      have sum : i + j = n := mem_antidiagonal.mp hij
      have pos : i ≠ 0 := by
        rintro rfl
        simp [← sum] at ne
      rw [ih j (by omega), mul_zero]
    rw [eq, coeff_zero] at row
    exact unit.mul_right_inj.mp (row.symm.trans (mul_zero _).symm)

theorem cancel_mul_of_unit_constant (unit : IsUnit (P.coeff 0)) (eq : P * A = P * B) :
    A = B := by
  apply sub_eq_zero.mp
  exact zero_of_mul_of_unit_constant unit (by rw [mul_sub, eq, sub_self])

/-- A square determines its root if the sum of the constant rows is a unit. -/
theorem eq_of_sq_eq_of_unit_sum (unit : IsUnit (P.coeff 0 + Q.coeff 0))
    (eq : P ^ 2 = Q ^ 2) : P = Q := by
  rw [← coeff_add] at unit
  apply sub_eq_zero.mp
  apply zero_of_mul_of_unit_constant unit
  rw [← sq_sub_sq, eq, sub_self]

#print axioms eq_of_sq_eq_of_unit_sum
#print axioms zero_of_mul_of_unit_constant
#print axioms cancel_mul_of_unit_constant

end LeanProofs.IPRA.Algebra
