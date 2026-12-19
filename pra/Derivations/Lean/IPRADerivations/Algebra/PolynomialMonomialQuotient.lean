import IPRADerivations.Algebra.PolynomialConstantCancellation
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # The denominator of a monomial coordinate

If a reduced numerator V of degree at most ν is c X^ν times B,
reading row ν+i kills B[i] for every positive i. For B = P²
with P(0) = 1, the unit 2 fixes P even in a nonreduced ring.
The identity with the monomial must hold over that ring itself. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

variable {R : Type*} [CommRing R] {V B P : R[X]} {c : R} {ν : ℕ}

theorem monomial_factor_constant (bound : V.natDegree ≤ ν) (unit : IsUnit c)
    (eq : V = C c * X^ν * B) : B = C (B.coeff 0) := by
  apply eq_C_of_natDegree_le_zero
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  have zero := coeff_eq_zero_of_natDegree_lt (bound.trans_lt (Nat.lt_add_of_pos_left hi))
  rw [eq, mul_assoc, coeff_C_mul, coeff_X_pow_mul] at zero
  exact unit.mul_right_inj.mp (zero.trans (mul_zero _).symm)

theorem monomial_denominator_one (bound : V.natDegree ≤ ν) (unit : IsUnit c)
    (two : IsUnit (2 : R)) (p0 : P.coeff 0 = 1) (eq : V = C c * X^ν * P^2) :
    P = 1 := by
  apply eq_of_sq_eq_of_unit_sum
  · rw [p0, AddMonoidAlgebra.coeff_one_zero, one_add_one_eq_two]
    exact two
  have h := monomial_factor_constant bound unit eq
  rw [sq, mul_coeff_zero, p0, one_mul, map_one] at h
  rw [sq, h, one_pow]

/-- Over a reduced ring the same conclusion holds for any positive
multiplicity, including multiplicities divisible by the characteristic. -/
theorem monomial_denominator_one_of_reduced [IsReduced R] {k : ℕ} (hk : k ≠ 0)
    (bound : V.natDegree ≤ ν) (unit : IsUnit c)
    (p0 : P.coeff 0 = 1) (eq : V = C c * X^ν * P^k) : P = 1 := by
  have h := monomial_factor_constant bound unit eq
  have small : P.natDegree ≤ 0 := by
    by_contra! pos
    have nonzero : P.leadingCoeff ^ k ≠ 0 := by
      intro nil
      have z : IsNilpotent P.leadingCoeff := ⟨k, nil⟩
      have zero := leadingCoeff_eq_zero.mp (isNilpotent_iff_eq_zero.mp z)
      simp [zero] at pos
    have high := natDegree_pow' nonzero
    rw [h, natDegree_C] at high
    exact (Nat.mul_pos (Nat.pos_of_ne_zero hk) pos).ne high
  rw [eq_C_of_natDegree_le_zero small, p0, map_one]

#print axioms monomial_denominator_one_of_reduced
#print axioms monomial_factor_constant
#print axioms monomial_denominator_one

end LeanProofs.IPRA.Algebra
