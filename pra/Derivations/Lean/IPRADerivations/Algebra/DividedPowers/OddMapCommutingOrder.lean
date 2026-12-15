import IPRADerivations.Algebra.PolynomialHomogeneousOrder
import IPRADerivations.Algebra.DividedPowers.OddMapCommuting

/-! # Vanishing forced by a commuting coordinate

At order k the two compositions give the same numerator row times
the k-th power and the first power of the second tangent. The
argument needs no smoothness assumption on the second coordinate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] {V P U Q : R[X]} {d e k : ℕ}

theorem composed_denominator_constant (P U Q : R[X]) (d : ℕ)
    (one : P.coeff 0 = 1) (zero : U.coeff 0 = 0) (unit : Q.coeff 0 = 1) :
    (composedDenominator P U Q d ^ 2).coeff 0 = 1 := by
  have w : (Q^2).coeff 0 = 1 := by rw [pow_coeff_zero, unit, one_pow]
  rw [pow_coeff_zero, composedDenominator, mul_coeff_zero, homogeneousSubst_zero _ _ zero w,
    one, unit, one_mul, one_pow]

theorem CommuteCoordinates.compare_order (comm : CommuteCoordinates V P U Q d e)
    (pos : 0 < k) (le : k ≤ 2*d+1) (low : X^k ∣ V)
    (one : P.coeff 0 = 1) (zero : U.coeff 0 = 0) (unit : Q.coeff 0 = 1) :
    V.coeff k * (U.coeff 1 ^ k - U.coeff 1) = 0 := by
  have v0 := X_pow_dvd_iff.mp low 0 pos
  have u : X^1 ∣ U := by rw [pow_one]; exact X_dvd_iff.mpr zero
  have left := homogeneousSubst_first le (by decide : 0 < 1) low u
    (show (Q^2).coeff 0 = 1 by rw [pow_coeff_zero, unit, one_pow])
    (composed_denominator_constant Q V P e unit v0 one)
  have right := homogeneousSubst_first (by omega : 1 ≤ 2*e+1) pos u low
    (show (P^2).coeff 0 = 1 by rw [pow_coeff_zero, one, one_pow])
    (composed_denominator_constant P U Q d one zero unit)
  unfold CommuteCoordinates composedNumerator at comm
  rw [one_mul, comm] at left
  rw [mul_one, pow_one, left] at right
  rw [mul_sub, right, mul_comm, sub_self]

theorem CommuteCoordinates.vanish [IsDomain R] (comm : CommuteCoordinates V P U Q d e)
    (pos : 0 < k) (le : k ≤ 2*d+1) (low : X^k ∣ V)
    (one : P.coeff 0 = 1) (zero : U.coeff 0 = 0) (unit : Q.coeff 0 = 1)
    (different : U.coeff 1 ^ k ≠ U.coeff 1) :
    V.coeff k = 0 :=
  (mul_eq_zero.mp (comm.compare_order pos le low one zero unit)).resolve_right
    (sub_ne_zero.mpr different)

#print axioms CommuteCoordinates.compare_order
#print axioms CommuteCoordinates.vanish

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
