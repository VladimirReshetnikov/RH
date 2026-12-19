import Mathlib.RingTheory.PowerSeries.Inverse
import IPRADerivations.Algebra.PowerSeries.SubstitutionOrder
import IPRADerivations.Algebra.DividedPowers.OddMapSeries
import IPRADerivations.Algebra.DividedPowers.TangentCoordinate

/-! # Applying an odd coordinate to a horizontal series

The denominator has constant coefficient one. Differentiate the
cleared equation and use the pullback in the source ring. This
argument involves no division by the tangent or the speed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open PowerSeries FormalSeries
open Polynomial (aeval)

variable {R : Type*} [CommRing R] {a z t u : R} {V P : Polynomial R} {d : ℕ}
  {f : PowerSeries R}

theorem series_chain {g : PowerSeries R} (hg : aeval f V = g * aeval f P ^ 2) :
    derivative g * aeval f P ^ 3 = derivative f * aeval f (jacobian V P) := by
  have chain := congrArg (derivative (R := R)) hg
  rw [Derivation.comp_aeval_eq, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivative_pow, Derivation.comp_aeval_eq, smul_eq_mul] at chain
  norm_num at chain
  rw [jacobian, map_sub, map_mul, map_mul, map_mul, map_ofNat, hg]
  linear_combination -aeval f P * chain

theorem TangentCoordinate.jacobian_constant (h : TangentCoordinate a u V P d) :
    (jacobian V P).coeff 0 = u := by
  change Polynomial.constantCoeff (jacobian V P) = _
  simp [jacobian, Polynomial.coeff_derivative, h.p0, h.v0, h.tangent]

theorem TangentCoordinate.series_action (h : TangentCoordinate a u V P d) (hf : HorizontalSeries a t f) :
    ∃ g : PowerSeries R, aeval f V = g * aeval f P ^ 2 ∧ HorizontalSeries a (t*u) g := by
  let B := aeval f P
  have hb : constantCoeff B = 1 := (constant_aeval_origin hf.origin P).trans h.p0
  have hu : IsUnit B := isUnit_iff_constantCoeff.mpr (hb.symm ▸ isUnit_one)
  obtain ⟨g, hg⟩ := ((hu.pow 2).dvd : B^2 ∣ aeval f V)
  rw [mul_comm] at hg
  have zero : constantCoeff g = 0 := by
    have eq := (constant_aeval_origin hf.origin V).trans h.v0
    simpa only [hg, map_mul, map_pow, hb, one_pow, mul_one] using eq
  have diff : derivative g * B ^ 3 = derivative f * aeval f (jacobian V P) := series_chain hg
  refine ⟨g, hg, zero, ?_, ?_⟩
  · have top := congrArg constantCoeff diff
    rw [map_mul, map_pow, hb, one_pow, mul_one, map_mul, hf.tangent,
      constant_aeval_origin hf.origin] at top
    rwa [h.jacobian_constant] at top
  · have eq := congrArg (aeval f) h.pullback
    simp only [H, oddCubic, map_mul, map_pow, map_add, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C] at eq
    change H (C a) f * aeval f (jacobian V P) ^ 2 = C u * oddCubic (C a) (aeval f V) B at eq
    rw [hg] at eq
    apply (hu.pow 6).mul_left_inj.mp
    calc
      _ = H (C a) X * (derivative g * B ^ 3) ^ 2 := by ring
      _ = H (C a) X * derivative f ^ 2 * aeval f (jacobian V P) ^ 2 := by rw [diff]; ring
      _ = C t * (H (C a) f * aeval f (jacobian V P) ^ 2) := by rw [hf.pullback, mul_assoc]
      _ = _ := by rw [eq, map_mul]; unfold oddCubic H; ring

theorem OddCoordinate.series_action (h : OddCoordinate a z V P d) (hf : HorizontalSeries a t f) :
    ∃ g : PowerSeries R, aeval f V = g * aeval f P ^ 2 ∧ HorizontalSeries a (t*z^2) g :=
  h.horizontal.series_action hf

#print axioms OddCoordinate.series_action
#print axioms series_chain
#print axioms TangentCoordinate.jacobian_constant
#print axioms TangentCoordinate.series_action

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
