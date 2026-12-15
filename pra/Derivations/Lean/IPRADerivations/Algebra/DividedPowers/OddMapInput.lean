import IPRADerivations.Algebra.DividedPowers.OddMapInfinity
import IPRADerivations.Algebra.DividedPowers.OddMap

/-! # An odd map from its coordinate alone

The squared Jacobian equation is the pullback of the curve equation.
With a unit speed it determines a velocity polynomial. A unit top
row of the numerator then forces the top row of the denominator
and the leading relation used by the theta identity. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] {a z i : R} {P V D : R[X]} {d : ℕ}

theorem H_top (a : R) : PolynomialTop (H (C a) X) 3 4 := by
  have den : PolynomialTop (1 : R[X]) 0 1 := by simpa using PolynomialTop.constant (1 : R)
  have top := odd_cubic_top den PolynomialTop.variable_top a
  rw [show H (C a) X = oddCubic (C a) X 1 by unfold H oddCubic; ring]
  simpa using top

theorem OddMap.of_numerator_unit
    (two : IsUnit (2 : R)) (speed : IsUnit z)
    (p0 : P.coeff 0 = 1) (v0 : V.coeff 0 = 0) (d0 : D.coeff 0 = z)
    (cop : IsCoprime P V) (den : P.natDegree ≤ d)
    (num : V.natDegree ≤ 2*d+1) (unit : IsUnit (V.coeff (2*d+1)))
    (jac : derivative V * P - 2 * V * derivative P = C z * D)
    (curve : H (C a) X * D ^ 2 = oddCubic (C a) V P) : OddMap a z V P D d := by
  have dp : PolynomialTop P d (P.coeff d) := ⟨den, rfl⟩
  have dv : PolynomialTop V (2*d+1) (V.coeff (2*d+1)) := ⟨num, rfl⟩
  have four : IsUnit (4 : R) := by
    rw [show (4 : R) = 2*2 by ring]
    exact two.mul two
  have lead := leading_relation dp dv (H_top a) (odd_cubic_top dp dv a) four unit jac curve
  have sqTop := (speed.pow 2).mul unit
  rw [lead, sq] at sqTop
  exact ⟨⟨p0, v0, d0, cop, den, num, isUnit_of_mul_isUnit_left sqTop, lead, jac, curve⟩,
    two, speed⟩

noncomputable def jacobian (V P : R[X]) := derivative V * P - 2 * V * derivative P

structure OddCoordinate (a z : R) (V P : R[X]) (d : ℕ) : Prop where
  p0 : P.coeff 0 = 1
  v0 : V.coeff 0 = 0
  tangent : V.coeff 1 = z^2
  cop : IsCoprime P V
  den : P.natDegree ≤ d
  num : V.natDegree ≤ 2*d+1
  unit : IsUnit (V.coeff (2*d+1))
  pullback : H (C a) X * jacobian V P ^ 2 = C z ^ 2 * oddCubic (C a) V P

theorem OddCoordinate.toOddMap (h : OddCoordinate a z V P d)
    (two : IsUnit (2 : R)) (inv : z * i = 1) :
    OddMap a z V P (C i * jacobian V P) d := by
  have left : C z * C i = (1 : R[X]) := by rw [← map_mul, inv, map_one]
  apply OddMap.of_numerator_unit two (isUnit_iff_exists_inv.mpr ⟨_, inv⟩)
    h.p0 h.v0 _ h.cop h.den h.num h.unit
  · rw [← mul_assoc, left, one_mul]
    rfl
  · rw [mul_pow, mul_left_comm, h.pullback, ← mul_assoc, ← mul_pow, mul_comm (C i), left,
      one_pow, one_mul]
  · change constantCoeff (C i * jacobian V P) = z
    simp [jacobian, coeff_derivative, h.p0, h.v0, h.tangent]
    rw [sq, ← mul_assoc, mul_comm i, inv, one_mul]

#print axioms OddMap.of_numerator_unit
#print axioms OddCoordinate.toOddMap

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
