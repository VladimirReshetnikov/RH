import IPRADerivations.Algebra.PolynomialConstantCancellation
import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity
import Mathlib.Algebra.Polynomial.Derivative

/-! # Differentiating the curve equation for an odd map

Write x ↦ V/P² and v ↦ Dv/P³ for the image of the coordinate and
velocity. Differentiation gives the second motion equation after
cancelling 2D. Its constant coefficient suffices for cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R]

def oddCubic (a V P : R) : R :=
  4 * V ^ 3 + a ^ 2 * V ^ 2 * P ^ 2 + 4 * V * P ^ 4

def oddSlope (a V P : R) : R :=
  2 * P ^ 4 + 6 * V ^ 2 + a ^ 2 * V * P ^ 2

theorem odd_cubic_derivative (a : R) (V P : R[X]) :
    P * derivative (oddCubic (C a) V P) - 6 * derivative P * oddCubic (C a) V P =
      2 * (derivative V * P - 2 * V * derivative P) * oddSlope (C a) V P := by
  unfold oddCubic oddSlope
  simp only [map_add, derivative_mul, derivative_pow, derivative_C, derivative_ofNat]
  norm_num
  simp only [map_ofNat]
  ring

theorem odd_map_differential_of_regular (a : R) (W L V P D z : R[X])
    (slope : derivative W = 2 * L)
    (jac : derivative V * P - 2 * V * derivative P = z * D)
    (curve : W * D ^ 2 = oddCubic (C a) V P)
    (regular : IsLeftRegular (2 * D)) :
    W * (P * derivative D - 3 * derivative P * D) + L * P * D =
      z * oddSlope (C a) V P := by
  have eq := odd_cubic_derivative a V P
  rw [jac, ← curve, derivative_mul, slope, derivative_sq, map_ofNat] at eq
  apply regular.eq_iff.mp
  linear_combination eq

theorem odd_map_differential (a : R) (W L V P D z : R[X])
    (slope : derivative W = 2 * L)
    (jac : derivative V * P - 2 * V * derivative P = z * D)
    (curve : W * D ^ 2 = oddCubic (C a) V P)
    (unit : IsUnit ((2 * D).coeff 0)) :
    W * (P * derivative D - 3 * derivative P * D) + L * P * D =
      z * oddSlope (C a) V P := by
  apply odd_map_differential_of_regular a W L V P D z slope jac curve
  exact fun _ _ eq => cancel_mul_of_unit_constant unit eq

theorem odd_map_motion (a : R) (W L V P D z : R[X])
    (slope : derivative W = 2 * L)
    (jac : derivative V * P - 2 * V * derivative P = z * D)
    (curve : W * D ^ 2 = oddCubic (C a) V P)
    (unit : IsUnit ((2 * D).coeff 0)) :
    P ^ 2 * derivative V - V * derivative (P ^ 2) = z * (P * D) ∧
      (P ^ 2 * derivative (P * D) - 2 * (P * D) * derivative (P ^ 2)) * W +
        P * D * P ^ 2 * L =
          z * P ^ 2 * (2 * (P ^ 2) ^ 2 + 6 * V ^ 2 + C a ^ 2 * V * P ^ 2) := by
  have diff := odd_map_differential a W L V P D z slope jac curve unit
  unfold oddSlope at diff
  rw [derivative_sq, map_ofNat, derivative_mul]
  constructor
  · linear_combination P * jac
  · linear_combination P ^ 2 * diff

#print axioms odd_cubic_derivative
#print axioms odd_map_differential_of_regular
#print axioms odd_map_differential
#print axioms odd_map_motion

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
