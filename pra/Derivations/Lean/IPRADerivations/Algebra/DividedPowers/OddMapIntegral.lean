import IPRADerivations.Algebra.PolynomialScalarDivisibility
import IPRADerivations.Algebra.DividedPowers.OddMapInput

/-! # The integral derivative quotient before reduction

Work over the good model while the speed is nonzero but possibly
a nonunit. The coefficient of X in H is 4, so one can cancel H
modulo the square of the speed and descend from a square to its
root in the integrally closed polynomial ring. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  {a z : R} {V P : R[X]} {d : ℕ}

theorem integral_jacobian (two : IsUnit (2 : R))
    (curve : H (C a) X * jacobian V P ^ 2 = C z ^ 2 * oddCubic (C a) V P) :
    C z ∣ jacobian V P := by
  let W : R[X] := 4 + 4 * X ^ 2 + C a ^ 2 * X
  have u : IsUnit (W.coeff 0) := by
    have row : constantCoeff W = 4 := by simp [W]
    change IsUnit (constantCoeff W)
    rw [row, show (4 : R) = 2*2 by ring]
    exact two.mul two
  have split : H (C a) X = X * W := by unfold H W; ring
  rw [split] at curve
  exact scalar_dvd_cancel_power (by decide : 2 ≠ 0) u ⟨_, curve⟩

theorem OddCoordinate.integral_velocity (h : OddCoordinate a z V P d)
    (two : IsUnit (2 : R)) (nz : z ≠ 0) :
    ∃! D : R[X], jacobian V P = C z * D ∧ D.coeff 0 = z ∧
      H (C a) X * D^2 = oddCubic (C a) V P := by
  obtain ⟨D, jac⟩ := integral_jacobian two h.pullback
  have cnz : C z ≠ 0 := C_ne_zero.mpr nz
  refine ⟨D, ⟨jac, ?_, ?_⟩, fun E eq => mul_left_cancel₀ cnz (eq.1.symm.trans jac)⟩
  · have eq := congrArg (constantCoeff : R[X] →+* R) jac
    simp [jacobian, coeff_derivative, h.p0, h.v0, h.tangent] at eq
    apply mul_left_cancel₀ nz
    exact eq.symm.trans (sq z)
  · have eq := h.pullback
    rw [jac, mul_pow, mul_left_comm] at eq
    exact mul_left_cancel₀ (pow_ne_zero 2 cnz) eq

#print axioms integral_jacobian
#print axioms OddCoordinate.integral_velocity

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
