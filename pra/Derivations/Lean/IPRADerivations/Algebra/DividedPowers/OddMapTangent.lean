import IPRADerivations.Algebra.DividedPowers.OddMapJacobian

/-! # Speed and tangent of a map between translated cubics

The source and target parameters can differ. Evaluate the differentiated
curve identity at zero to identify the scalar quotient of the Jacobian
with the constant row of D. This works even when that row vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R]

structure OddCover (u a : R) (V P D : R[X]) (d : ℕ) : Prop where
  p0 : P.coeff 0 = 1
  v0 : V.coeff 0 = 0
  cop : IsCoprime P V
  den : P.natDegree ≤ d
  num : V.natDegree ≤ 2*d+1
  top : IsUnit (V.coeff (2*d+1))
  vel : D.natDegree ≤ 3*d
  curve : H (C u) X * D^2 = oddCubic (C a) V P

namespace OddCover

variable {u a : R} {V P D : R[X]} {d : ℕ}

theorem speed (h : OddCover u a V P D d) (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64)) :
    jacobian V P = C (D.coeff 0) * D := by
  obtain ⟨z, eq⟩ := jacobian_scalar two good h.cop h.den h.num h.top (H_top u) h.vel h.curve
  have unit := velocity_top two h.den h.num h.top (H_top u) h.vel h.curve
  have top : PolynomialTop D (3*d) (D.coeff (3*d)) := ⟨h.vel, rfl⟩
  have reg : IsLeftRegular (2 * D) := by
    have two' : IsUnit (2 : R[X]) := by simpa only [map_ofNat] using two.map (C : R →+* R[X])
    exact two'.isRegular.left.mul (top.left_regular unit)
  have diff := odd_map_differential_of_regular a _ _ V P D (C z) (H_derivative u) eq h.curve reg
  have row := congrArg (constantCoeff : R[X] →+* R) diff
  have atZero : 2 * D.coeff 0 = z * 2 := by
    simpa [H, K, oddSlope, pow_coeff_zero, h.p0, h.v0] using row
  rw [mul_comm z] at atZero
  rw [eq, two.mul_right_inj.mp atZero]

theorem tangent (h : OddCover u a V P D d) (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64)) :
    V.coeff 1 = D.coeff 0 ^ 2 := by
  have row := congrArg (constantCoeff : R[X] →+* R) (h.speed two good)
  simpa [jacobian, coeff_derivative, h.p0, h.v0, sq] using row

theorem zero_jacobian [IsReduced R] (h : OddCover u a V P D d)
    (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64)) (zero : V.coeff 1 = 0) :
    jacobian V P = 0 := by
  have nil : IsNilpotent (D.coeff 0) := ⟨2, (h.tangent two good).symm.trans zero⟩
  rw [h.speed two good, isNilpotent_iff_eq_zero.mp nil, map_zero, zero_mul]

#print axioms speed
#print axioms tangent
#print axioms zero_jacobian

end OddCover
end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
