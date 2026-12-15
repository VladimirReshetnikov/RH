import IPRADerivations.Algebra.DividedPowers.ThetaInfinity

/-! # The theta constant of a normalized odd rational map

The curve congruence removes the finite denominator and the leading
term normalization removes the pole at infinity. The remaining
constant is twice the linear coefficient of the denominator root. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] {P V U L : R[X]} {d : ℕ} {a b u : R}

private theorem value_at_zero (n u : R) (p0 : P.coeff 0 = 1)
    (v0 : V.coeff 0 = 0) (l0 : L.coeff 0 = 2) :
    (thetaNumerator (X * U) L P V u - C n * X * P ^ 2).coeff 0 = 2 * P.coeff 1 := by
  change constantCoeff (thetaNumerator (X * U) L P V u - C n * X * P ^ 2) = 2 * P.coeff 1
  simp [thetaNumerator, p0, v0, l0, coeff_derivative]

theorem theta_constant
    (den : PolynomialTop P d a) (num : PolynomialTop V (2*d+1) b)
    (cubic : PolynomialTop U 2 4) (slope : PolynomialTop L 2 6)
    (p0 : P.coeff 0 = 1) (v0 : V.coeff 0 = 0) (l0 : L.coeff 0 = 2)
    (unit : IsUnit a) (lead : u * b = a ^ 2)
    (diff : derivative (X * U) = 2 * L) (two : IsCoprime P 2)
    (cop : IsCoprime P V) (speed : IsCoprime P (C u))
    (curve : P ^ 2 ∣ X * U * (derivative V * P - 2 * V * derivative P) ^ 2 - 4 * C u * V ^ 3) :
    X * U * (derivative (derivative P) * P - derivative P ^ 2) +
        L * derivative P * P =
      (C (2 * (d : R) + 1) * X + C (2 * P.coeff 1)) * P ^ 2 - C u * V := by
  have p2 : (P ^ 2).coeff 0 = 1 := by
    change constantCoeff (P ^ 2) = 1
    rw [map_pow, show constantCoeff P = 1 from p0, one_pow]
  have div := theta_denominator diff two cop speed curve
  have degree := theta_infinity den num cubic slope lead
  have eq := den.square.eq_constant_mul (unit.pow 2) p2 degree
    (dvd_sub div (dvd_mul_left _ _))
  rw [value_at_zero _ _ p0 v0 l0] at eq
  unfold thetaNumerator at eq
  linear_combination eq

#print axioms theta_constant

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
