import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Tracking a coefficient at a polynomial degree bound

Over rings with zero divisors a product can lose its expected degree.
Keep the upper bound and the coefficient there, which may be zero.
The operator X d/dX preserves the bound even at degree zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

variable {R : Type*} [CommRing R]

structure PolynomialTop (P : R[X]) (d : ℕ) (a : R) : Prop where
  bound : P.natDegree ≤ d
  coeff : P.coeff d = a

namespace PolynomialTop

variable {P Q : R[X]} {d e : ℕ} {a b : R}

theorem reindex (h : PolynomialTop P d a) (he : d = e) : PolynomialTop P e a :=
  he ▸ h

theorem low (h : P.natDegree < d) : PolynomialTop P d 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem constant (a : R) : PolynomialTop (C a) 0 a :=
  ⟨by simp, coeff_C_zero⟩

theorem variable_top : PolynomialTop (X : R[X]) 1 1 :=
  ⟨natDegree_X_le, by simp⟩

theorem add (h : PolynomialTop P d a) (g : PolynomialTop Q d b) :
    PolynomialTop (P + Q) d (a + b) :=
  ⟨natDegree_add_le_of_degree_le h.bound g.bound, by rw [coeff_add, h.coeff, g.coeff]⟩

theorem sub (h : PolynomialTop P d a) (g : PolynomialTop Q d b) :
    PolynomialTop (P - Q) d (a - b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.bound g.bound), by rw [coeff_sub, h.coeff, g.coeff]⟩

theorem mul (h : PolynomialTop P d a) (g : PolynomialTop Q e b) :
    PolynomialTop (P * Q) (d + e) (a * b) :=
  ⟨natDegree_mul_le_of_le h.bound g.bound,
    by rw [coeff_mul_add_eq_of_natDegree_le h.bound g.bound, h.coeff, g.coeff]⟩

theorem square (h : PolynomialTop P d a) : PolynomialTop (P ^ 2) (2*d) (a ^ 2) := by
  rw [sq, sq, two_mul]
  exact h.mul h

theorem euler (h : PolynomialTop P d a) : PolynomialTop (X * derivative P) d (a * d) := by
  constructor
  · refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    rintro (_ | n) hn
    · exact coeff_X_mul_zero _
    rw [coeff_X_mul, coeff_derivative, coeff_eq_zero_of_natDegree_lt (h.bound.trans_lt hn), zero_mul]
  · cases d with
    | zero => simp
    | succ d => rw [coeff_X_mul, coeff_derivative, h.coeff, Nat.cast_succ]

theorem lower (h : PolynomialTop P (d+1) 0) : P.natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | lt
  · exact h.coeff
  exact coeff_eq_zero_of_natDegree_lt (h.bound.trans_lt lt)

theorem left_regular (h : PolynomialTop P d a) (unit : IsUnit a) : IsLeftRegular P := by
  intro B C eq
  change P * B = P * C at eq
  have v : P * (B - C) = 0 := by rw [mul_sub, eq, sub_self]
  have top : PolynomialTop (B-C) (B-C).natDegree (B-C).leadingCoeff := ⟨le_rfl, rfl⟩
  have row := (h.mul top).coeff
  rw [v, coeff_zero] at row
  exact sub_eq_zero.mp (leadingCoeff_eq_zero.mp
    (unit.mul_right_inj.mp (row.symm.trans (mul_zero a).symm)))

theorem exists_constant_mul (h : PolynomialTop P d a) (unit : IsUnit a)
    (bound : Q.natDegree ≤ d) (div : P ∣ Q) : ∃ b : R, Q = C b * P := by
  obtain ⟨B, rfl⟩ := div
  have small : B.natDegree ≤ 0 := by
    by_contra! pos
    have top : PolynomialTop B B.natDegree B.leadingCoeff := ⟨le_rfl, rfl⟩
    have eq := (h.mul top).coeff.symm.trans
      (coeff_eq_zero_of_natDegree_lt (bound.trans_lt (Nat.lt_add_of_pos_right pos)))
    have z : B = 0 := leadingCoeff_eq_zero.mp (unit.mul_right_inj.mp (eq.trans (mul_zero a).symm))
    simp [z] at pos
  exact ⟨B.coeff 0, by rw [← eq_C_of_natDegree_le_zero small, mul_comm]⟩

/-- A divisor with unit top coefficient and constant term one determines
the entire quotient when the dividend has the same degree bound. -/
theorem eq_constant_mul (h : PolynomialTop P d a) (unit : IsUnit a) (one : P.coeff 0 = 1)
    (bound : Q.natDegree ≤ d) (div : P ∣ Q) : Q = C (Q.coeff 0) * P := by
  obtain ⟨b, eq⟩ := h.exists_constant_mul unit bound div
  rw [eq, coeff_C_mul, one, mul_one]

#print axioms left_regular
#print axioms exists_constant_mul
#print axioms euler
#print axioms eq_constant_mul

end PolynomialTop
end LeanProofs.IPRA.Algebra
