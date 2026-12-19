import IPRADerivations.Algebra.DividedPowers.TangentCoordinate
import IPRADerivations.Algebra.DividedPowers.SepticMap
import Mathlib.Tactic.ComputeDegree

/-! # A degree-seven tangent over the ground ring

The squared pullback and the coprimality test use only k² = 7
and a² = 3k. No square root of −1 is required. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R]

def septicQ (k x : R) := k + 7*x + 2*k*x^2 + x^3

def septicW (k x : R) := 1 + k*x + 3*x^2 + k*x^3 + 3*x^4 + k*x^5 + x^6

theorem septic_coprime (k x : R) (hk : k^2 = 7) : IsCoprime (septicP k x) (septicA k x) := by
  have hx : IsCoprime (septicP k x) x := by
    refine ⟨1, -(2*k + 7*x + k*x^2), ?_⟩
    unfold septicP
    ring
  have hq : IsCoprime (septicP k x) (septicQ k x) := by
    refine ⟨-(41 + 23*k*x + 14*x^2), 6*k + 63*x + 14*k*x^2, ?_⟩
    unfold septicP septicQ
    grind
  rw [septic_A_square k x hk, sq]
  exact hx.neg_right.mul_right (hq.mul_right hq)

theorem septic_jacobian (k : R) (hk : k^2 = 7) :
    jacobian (septicA (C k) X) (septicP (C k) X) =
      -C k * septicQ (C k) X * septicW (C k) X := by
  have h : C k ^ 2 = (7 : R[X]) := by rw [← map_pow, hk, map_ofNat]
  unfold jacobian septicA septicP septicQ septicW
  simp [derivative_mul, map_ofNat]
  grind

theorem septic_cubic (a k x : R) (hk : k^2 = 7) (ha : a^2 = 3*k) :
    H a x * (-k * septicQ k x * septicW k x)^2 =
      -7 * oddCubic a (septicA k x) (septicP k x) := by
  have eq : H a x * septicW k x ^ 2 =
      x * (4*x^2*septicQ k x ^ 4 - a^2*x*septicQ k x ^ 2*septicP k x ^ 2 + 4*septicP k x ^ 4) := by
    unfold H septicW septicQ septicP
    rw [ha]
    grind
  rw [septic_A_square k x hk, mul_pow, mul_pow, neg_sq, hk, mul_left_comm, eq]
  unfold oddCubic septicQ
  ring

theorem septic_tangent (a k : R) (hk : k^2 = 7) (ha : a^2 = 3*k) :
    TangentCoordinate a (-7) (septicA (C k) X) (septicP (C k) X) 3 := by
  have h : C k ^ 2 = (7 : R[X]) := by rw [← map_pow, hk, map_ofNat]
  refine ⟨?_, ?_, ?_, septic_coprime _ _ h, ?_, ?_, ?_, ?_⟩
  · change constantCoeff (septicP (C k) X) = 1
    simp [septicP]
  · rw [septic_A_square _ _ h, neg_mul, coeff_neg, coeff_X_mul_zero, neg_zero]
  · rw [septic_A_square _ _ h, neg_mul, coeff_neg, coeff_X_mul]
    change -constantCoeff _ = _
    simp only [map_pow, map_add, map_mul]
    simp [hk]
  · unfold septicP
    compute_degree
  · unfold septicA
    compute_degree
  · have top : (septicA (C k) X).coeff (2*3+1) = -1 := by
      unfold septicA
      compute_degree <;> norm_num [coeff_mul_X_pow', coeff_X]
    rw [top]
    exact isUnit_one.neg
  · rw [septic_jacobian k hk, map_neg, map_ofNat]
    exact septic_cubic _ _ _ h (by rw [← map_pow, ha, map_mul, map_ofNat])

#print axioms septic_coprime
#print axioms septic_jacobian
#print axioms septic_cubic
#print axioms septic_tangent

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
