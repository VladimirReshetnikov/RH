import IPRADerivations.Algebra.DividedPowers.OddMapSeries
import IPRADerivations.Algebra.DividedPowers.OddMapInput

/-! # Applying an odd coordinate to a horizontal series

The denominator has constant coefficient one. Differentiate the
cleared equation and use the pullback in the source ring. This
argument involves no division by the tangent or the speed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open PowerSeries
open Polynomial (aeval)

variable {R : Type*} [CommRing R] {a z t : R} {V P : Polynomial R} {d : ℕ}
  {f : PowerSeries R}

theorem constant_aeval_origin (hf : constantCoeff f = 0) (p : Polynomial R) :
    constantCoeff (aeval f p) = p.coeff 0 := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hf, Polynomial.coeff_zero_eq_eval_zero]
  have h : (constantCoeff (R := R)).comp (algebraMap R (PowerSeries R)) = RingHom.id R := by
    ext r
    exact constantCoeff_C r
  rw [h]
  rfl

theorem series_chain {g : PowerSeries R} (hg : aeval f V = g * aeval f P ^ 2) :
    derivative R g * aeval f P ^ 3 = derivative R f * aeval f (jacobian V P) := by
  have chain := congrArg (derivative R) hg
  rw [Derivation.comp_aeval_eq, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivative_pow, Derivation.comp_aeval_eq, smul_eq_mul] at chain
  norm_num at chain
  rw [jacobian, map_sub, map_mul, map_mul, map_mul, map_ofNat, hg]
  linear_combination -aeval f P * chain

theorem OddCoordinate.jacobian_constant (h : OddCoordinate a z V P d) :
    (jacobian V P).coeff 0 = z^2 := by
  change Polynomial.constantCoeff (jacobian V P) = _
  simp [jacobian, Polynomial.coeff_derivative, h.p0, h.v0, h.tangent]

theorem OddCoordinate.series_action (h : OddCoordinate a z V P d) (hf : HorizontalSeries a t f) :
    ∃ g : PowerSeries R, aeval f V = g * aeval f P ^ 2 ∧ HorizontalSeries a (t*z^2) g := by
  let B := aeval f P
  have hb : constantCoeff B = 1 := (constant_aeval_origin hf.origin P).trans h.p0
  have hu : IsUnit B := isUnit_iff_constantCoeff.mpr (hb.symm ▸ isUnit_one)
  obtain ⟨g, hg⟩ := ((hu.pow 2).dvd : B^2 ∣ aeval f V)
  rw [mul_comm] at hg
  have zero : constantCoeff g = 0 := by
    have eq := (constant_aeval_origin hf.origin V).trans h.v0
    simpa only [hg, map_mul, map_pow, hb, one_pow, mul_one] using eq
  have diff : derivative R g * B ^ 3 = derivative R f * aeval f (jacobian V P) := series_chain hg
  refine ⟨g, hg, zero, ?_, ?_⟩
  · have top := congrArg constantCoeff diff
    rw [map_mul, map_pow, hb, one_pow, mul_one, map_mul, hf.tangent,
      constant_aeval_origin hf.origin] at top
    rwa [h.jacobian_constant] at top
  · have eq := congrArg (aeval f) h.pullback
    simp only [H, oddCubic, map_mul, map_pow, map_add, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C] at eq
    change H (C a) f * aeval f (jacobian V P) ^ 2 = C z ^ 2 * oddCubic (C a) (aeval f V) B at eq
    rw [hg] at eq
    apply (hu.pow 6).mul_left_inj.mp
    calc
      _ = H (C a) X * (derivative R g * B ^ 3) ^ 2 := by ring
      _ = H (C a) X * derivative R f ^ 2 * aeval f (jacobian V P) ^ 2 := by rw [diff]; ring
      _ = C t * (H (C a) f * aeval f (jacobian V P) ^ 2) := by rw [hf.pullback, mul_assoc]
      _ = _ := by rw [eq, map_mul, map_pow]; unfold oddCubic H; ring

#print axioms series_chain
#print axioms OddCoordinate.jacobian_constant
#print axioms OddCoordinate.series_action

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
