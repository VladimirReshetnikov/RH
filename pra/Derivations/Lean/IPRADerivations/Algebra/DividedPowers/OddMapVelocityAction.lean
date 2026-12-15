import IPRADerivations.Algebra.DividedPowers.OddMapRegular

/-! # Commuting a normalized velocity past an odd coordinate

Differentiate the two compositions while the speed is still cancellable.
The factors multiplying the velocity agree at the origin, even when the
first speed vanishes after reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open PowerSeries FormalSeries
open Polynomial (aeval)

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {a z y : R}
  {V P U Q D : Polynomial R} {d e : ℕ}

theorem OddCoordinate.velocity_action (h : OddCoordinate a z V P d) (k : OddCoordinate a y U Q e)
    (jac : jacobian V P = Polynomial.C z * D) :
    ∃ g A B : PowerSeries R, HorizontalSeries a (y^2) g ∧
      constantCoeff A = y^2 ∧ constantCoeff B = y^2 ∧
      aeval X D * A = aeval g D * B := by
  obtain ⟨f, hf, sf⟩ := h.series_action (horizontal_identity a)
  obtain ⟨g, hg, sg⟩ := k.series_action (horizontal_identity a)
  rw [one_mul] at sf sg
  obtain ⟨m, hm, sm⟩ := k.series_action sf
  obtain ⟨n, hn, sn⟩ := h.series_action sg
  rw [mul_comm (y^2)] at sn
  have eq := sm.unique sn (mul_ne_zero (pow_ne_zero _ h.speed_ne_zero) (pow_ne_zero _ k.speed_ne_zero))
  subst n
  let L := aeval X P * aeval f Q
  let T := aeval X Q * aeval g P
  let J := jacobian U Q
  have xl : constantCoeff L = 1 := by
    unfold L
    rw [map_mul, constant_aeval_origin constantCoeff_X,
      constant_aeval_origin sf.origin, h.p0, k.p0, one_mul]
  have xt : constantCoeff T = 1 := by
    unfold T
    rw [map_mul, constant_aeval_origin constantCoeff_X,
      constant_aeval_origin sg.origin, h.p0, k.p0, one_mul]
  refine ⟨g, aeval f J * T^3, aeval X J * L^3, sg, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, xt, one_pow, mul_one, constant_aeval_origin sf.origin]
    exact k.jacobian_constant
  · rw [map_mul, map_pow, xl, one_pow, mul_one, constant_aeval_origin constantCoeff_X]
    exact k.jacobian_constant
  have left : derivative R m * L^3 = C z * (aeval X D * aeval f J) := by
    unfold L
    rw [mul_pow, mul_comm (aeval X P ^ 3), ← mul_assoc, series_chain hm, mul_right_comm,
      series_chain hf, derivative_X, one_mul, jac, map_mul, Polynomial.aeval_C, mul_assoc]
    rfl
  have right : derivative R m * T^3 = C z * (aeval g D * aeval X J) := by
    unfold T
    rw [mul_pow, mul_comm (aeval X Q ^ 3), ← mul_assoc, series_chain hn, mul_right_comm,
      series_chain hg, derivative_X, one_mul, jac, map_mul, Polynomial.aeval_C, mul_comm,
      mul_assoc]
    rfl
  apply mul_left_cancel₀ (show C z ≠ (0 : PowerSeries R) from
    fun eq => h.speed_ne_zero (by simpa using congrArg constantCoeff eq))
  rw [← mul_assoc (aeval X D), ← mul_assoc (aeval g D), ← mul_assoc (C z) _ (T^3),
    ← mul_assoc (C z) _ (L^3),
    ← left, ← right, mul_right_comm]

#print axioms OddCoordinate.velocity_action

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
