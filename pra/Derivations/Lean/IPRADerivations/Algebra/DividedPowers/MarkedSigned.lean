import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The marked comparison on the signed cubic

The translation equation (T−s)(Y−s)=s(s−r) describes the branch
Y through r in terms of the branch T through zero. Clearing the
denominator gives both preservation of the cubic differential and
the logarithmic second derivative of 1−T/s. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Marked

variable {R : Type*} [CommRing R]

def signedH (α x : R) := 4*x + 3*α*x^2 - 4*x^3

theorem septic_roots (α r s : R) (half : R) (h2 : half * 2 = 1)
    (hα : α^2 = -7) (hr : 8*r = 1 + 3*α) (hs : 8*s = -1 + 3*α) :
    r*s = -1 ∧ 4*(r+s) = 3*α ∧ 4*(r-s) = 1 := by
  have cancel {x y : R} (h : 2*x = 2*y) : x = y := by
    have e := congrArg (half * ·) h
    simpa only [← mul_assoc,h2,one_mul] using e
  refine ⟨?_,?_,?_⟩
  · iterate 6 apply cancel
    linear_combination 8*s*hr + (1+3*α)*hs + 9*hα
  · apply cancel
    linear_combination hr + hs
  · apply cancel
    linear_combination hr - hs

theorem signed_factor (α r s x : R) (hrs : r*s = -1) (hα : 4*(r+s) = 3*α) :
    signedH α x = -4*x*(x-r)*(x-s) := by
  unfold signedH
  linear_combination 4*x*hrs - x^2*hα

theorem signed_differential (α r s T Y : R)
    (hrs : r*s = -1) (hα : 4*(r+s) = 3*α) (hy : (T-s)*(Y-s) = s*(s-r)) :
    (T-s)^4 * signedH α Y = (s*(s-r))^2 * signedH α T := by
  have y : (T-s)*Y = s*(T-r) := by linear_combination hy
  have yr : (T-s)*(Y-r) = (s-r)*T := by linear_combination hy
  rw [signed_factor α r s Y hrs hα,signed_factor α r s T hrs hα]
  calc
    _ = -4 * (T-s) * ((T-s)*Y) * ((T-s)*(Y-r)) * ((T-s)*(Y-s)) := by ring
    _ = _ := by rw [y,yr,hy]; ring

theorem signed_log_second (α r s T Y dT ddT : R)
    (hrs : r*s = -1) (hα : 4*(r+s) = 3*α) (hy : (T-s)*(Y-s) = s*(s-r))
    (hv : dT^2 = signedH α T) (ha : ddT = 2 + 3*α*T - 6*T^2) :
    (T-s)*ddT - dT^2 = 2*(Y-T)*(T-s)^2 := by
  rw [ha,hv,signedH,← hα]
  linear_combination -2*(T+s)*hrs - 2*(T-s)*hy

theorem signed_multiplier (r s T u x : R) (h : 4*(r-s) = 1)
    (hy : (T-s)*(r+u*x-s) = s*(s-r)) :
    (s-T)*(1+4*u*x) = s := by
  linear_combination -4*hy + T*h

#print axioms septic_roots
#print axioms signed_factor
#print axioms signed_differential
#print axioms signed_log_second
#print axioms signed_multiplier

end LeanProofs.IPRA.Algebra.DividedPowers.Marked
