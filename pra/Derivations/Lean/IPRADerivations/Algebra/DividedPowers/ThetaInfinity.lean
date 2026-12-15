import IPRADerivations.Algebra.PolynomialTop
import IPRADerivations.Algebra.DividedPowers.ThetaDenominator

/-! # The leading term of the theta numerator

Write W = XU. Multiplying the numerator by X lets us work with
Euler derivatives, which keep the same degree bound at every step.
The leading contributions at degree 2d + 2 cancel for n = 2d + 1. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] {P V U L : R[X]} {d : ℕ} {a b u : R}

private theorem euler_form (P V U L : R[X]) (u n : R) :
    let D := X * derivative P
    X * (thetaNumerator (X * U) L P V u - C n * X * P ^ 2) =
      P * (U * (X * derivative D) + (L - U) * D) -
        U * D ^ 2 + C u * (X * V) - C n * X ^ 2 * P ^ 2 := by
  unfold thetaNumerator
  dsimp only
  rw [derivative_mul, derivative_X]
  ring

theorem theta_infinity (den : PolynomialTop P d a) (num : PolynomialTop V (2*d+1) b)
    (cubic : PolynomialTop U 2 4) (slope : PolynomialTop L 2 6)
    (lead : u * b = a ^ 2) :
    (thetaNumerator (X * U) L P V u - C (2 * (d : R) + 1) * X * P ^ 2).natDegree ≤ 2*d := by
  let n : R := 2 * (d : R) + 1
  let E := thetaNumerator (X * U) L P V u - C n * X * P ^ 2
  have top : PolynomialTop (X * E) (2*d+1+1) 0 := by
    unfold E
    rw [euler_form]
    have x : PolynomialTop (X : R[X]) 1 1 := PolynomialTop.variable_top
    have first := den.mul ((cubic.mul den.euler.euler).add ((slope.sub cubic).mul den.euler))
    have second := cubic.mul den.euler.square
    have third := (PolynomialTop.constant u).mul (x.mul num)
    have last := ((PolynomialTop.constant n).mul x.square).mul den.square
    have bound := (((first.reindex (e := 2*d+1+1) (by omega)).sub
      (second.reindex (by omega))).add (third.reindex (by omega))).sub (last.reindex (by omega))
    refine ⟨bound.bound, bound.coeff.trans ?_⟩
    unfold n
    linear_combination lead
  change E.natDegree ≤ 2*d
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [← coeff_X_mul]
  exact coeff_eq_zero_of_natDegree_lt (top.lower.trans_lt (Nat.succ_lt_succ hi))

#print axioms theta_infinity

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
