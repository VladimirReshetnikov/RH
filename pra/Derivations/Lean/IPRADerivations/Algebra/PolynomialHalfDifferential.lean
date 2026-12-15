import IPRADerivations.Algebra.PolynomialHomogeneousTop
import Mathlib.Algebra.CharP.Invertible
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-! # Polynomial solutions of 2 W D′ + W′ D = 0

Dividing off one W at a time changes the coefficient of W′ by two.
If W and W′ are coprime this forces the next factor as long as the
corresponding odd number is a unit. In characteristic p the process
reaches the exponent (p−1)/2. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

variable {R : Type*} [CommRing R] {W D : R[X]} {d n : ℕ} {a : R}

private theorem derivative_power_factor (W : R[X]) (j : ℕ) :
    W * derivative (W^j) = (j : R[X]) * W^j * derivative W := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, derivative_mul, Nat.cast_succ]
    linear_combination W * ih

theorem half_differential_dvd (regular : IsLeftRegular W) (cop : IsCoprime W (derivative W))
    (units : ∀ j < d, IsUnit (2 * (j : R) + 1))
    (diff : 2 * W * derivative D + derivative W * D = 0) :
    W^d ∣ D := by
  induction d with
  | zero => simp
  | succ j ih =>
    obtain ⟨B, eq⟩ := ih fun i hi => units i (by omega)
    have step : (2 * (j : R[X]) + 1) * (derivative W * B) = W * (-2 * derivative B) := by
      apply (regular.pow j).eq_iff.mp
      rw [eq, derivative_mul] at diff
      linear_combination diff - 2 * B * derivative_power_factor W j
    have unit : IsUnit (2 * (j : R[X]) + 1) := by
      simpa only [map_add, map_mul, map_one, map_ofNat, map_natCast] using
        (units j (Nat.lt_succ_self _)).map (C : R →+* R[X])
    have mul : W ∣ derivative W * B := by
      obtain ⟨k, inv⟩ := unit.exists_left_inv
      exact ⟨k * (-2 * derivative B), by
        rw [mul_left_comm, ← step, ← mul_assoc, inv, one_mul]⟩
    rw [eq, pow_succ]
    exact mul_dvd_mul_left _ (cop.dvd_of_dvd_mul_left mul)

theorem half_differential_solution {p : ℕ} [CharP R p] (hp : p.Prime) (degree : 2*d+1 = p)
    (top : PolynomialTop W n a) (unit : IsUnit a)
    (cop : IsCoprime W (derivative W)) (bound : D.natDegree ≤ d*n)
    (diff : 2 * W * derivative D + derivative W * D = 0) :
    ∃ b : R, D = C b * W^d := by
  apply (top.pow d).exists_constant_mul (unit.pow d) bound
  refine half_differential_dvd (top.left_regular unit) cop ?_ diff
  intro j hj
  have u : IsUnit ((2*j+1 : ℕ) : R) :=
    (CharP.isUnit_natCast_iff hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  simpa using u

#print axioms half_differential_dvd
#print axioms half_differential_solution

end LeanProofs.IPRA.Algebra
