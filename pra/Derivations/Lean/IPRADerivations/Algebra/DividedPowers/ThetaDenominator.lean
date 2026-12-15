import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Removing the denominator in the theta identity

For a map V/P² put J = V′P − 2VP′. The curve equation determines
H J² modulo P². Differentiating a consequence of this congruence
gives the second factor of P in the theta numerator. This works over
rings with zero divisors and needs no splitting field. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] {P V W L : R[X]}

/-- A multiple of a separable polynomial is divisible by its square
if the derivative is also a multiple. -/
theorem square_dvd_of_derivative (cop : IsCoprime P (derivative P))
    (h : P ∣ V) (hd : P ∣ derivative V) : P ^ 2 ∣ V := by
  obtain ⟨A, rfl⟩ := h
  rw [derivative_mul] at hd
  have hA := cop.dvd_of_dvd_mul_left
    ((dvd_add_left (dvd_mul_right P (derivative A))).mp hd)
  rw [sq]
  exact mul_dvd_mul (dvd_refl _) hA

noncomputable def thetaNumerator (W L P V : R[X]) (u : R) :=
  P * (W * derivative (derivative P) + L * derivative P) -
    (W * derivative P ^ 2 - C u * V)

private noncomputable def remainderTerm (W P V : R[X]) (u : R) :=
  V * (W * derivative P ^ 2 - C u * V) - P * (W * derivative V * derivative P)

private theorem remainder_dvd {u : R}
    (two : IsCoprime P 2) (num : IsCoprime P V)
    (curve : P ^ 2 ∣ W * (derivative V * P - 2 * V * derivative P) ^ 2 - 4 * C u * V ^ 3) :
    P ^ 2 ∣ remainderTerm W P V u := by
  have cop : IsCoprime P (4 * V) := by
    rw [show (4 : R[X]) = 2 * 2 by ring]
    exact (two.mul_right two).mul_right num
  rw [sq] at curve ⊢
  apply (cop.mul_left cop).dvd_of_dvd_mul_left
  obtain ⟨Q, hQ⟩ := curve
  refine ⟨Q - W * derivative V ^ 2, ?_⟩
  unfold remainderTerm
  linear_combination hQ

private theorem derivative_relation (P V : R[X]) (u : R) (slope : derivative W = 2 * L) :
    P ∣ derivative (remainderTerm W P V u) + 2 * V * derivative (thetaNumerator W L P V u) := by
  refine ⟨2 * V * derivative (W * derivative (derivative P) + L * derivative P) -
    derivative (W * derivative V * derivative P), ?_⟩
  unfold remainderTerm thetaNumerator
  simp only [map_sub, derivative_mul, derivative_sq, derivative_C, slope, map_ofNat]
  ring

/-- The local curve equation implies divisibility of the theta numerator.
The speed square u and the numerator V need only be invertible modulo P. -/
theorem theta_denominator {u : R}
    (slope : derivative W = 2 * L) (two : IsCoprime P 2)
    (num : IsCoprime P V) (speed : IsCoprime P (C u))
    (curve : P ^ 2 ∣ W * (derivative V * P - 2 * V * derivative P) ^ 2 - 4 * C u * V ^ 3) :
    P ^ 2 ∣ thetaNumerator W L P V u := by
  have h := remainder_dvd two num curve
  have first : P ∣ W * derivative P ^ 2 - C u * V := by
    apply num.dvd_of_dvd_mul_left
    have hr : P ∣ remainderTerm W P V u := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h
    exact (dvd_sub_left (dvd_mul_right P _)).mp hr
  have simple : IsCoprime P (derivative P) := by
    obtain ⟨A, hA⟩ := first
    have cop := (speed.mul_right num).add_mul_left_right A
    rw [← hA, add_comm, sub_add_cancel, sq] at cop
    exact cop.of_mul_right_right.of_mul_right_right
  refine square_dvd_of_derivative simple (dvd_sub (dvd_mul_right P _) first) ?_
  have dh : P ∣ derivative (remainderTerm W P V u) := by
    simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
  have sum := derivative_relation P V u slope
  exact (two.mul_right num).dvd_of_dvd_mul_left ((dvd_add_right dh).mp sum)

#print axioms square_dvd_of_derivative
#print axioms theta_denominator

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
