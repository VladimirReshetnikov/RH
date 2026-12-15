import IPRADerivations.Algebra.DividedPowers.KummerHomogeneous
import IPRADerivations.Algebra.PolynomialHomogeneousCoprime

/-! # Good reduction prevents common factors in both binary steps

A common zero forces all three coefficients of the homogeneous
quadratic to vanish. At a zero of both end coefficients, the middle
one can vanish only on the singular locus. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

variable {R : Type*} [CommRing R] {a b v c u x : R}

theorem center_ne_zero [IsDomain R] (good : a^4 - 64 ≠ 0)
    (left : b ≠ 0 ∨ v ≠ 0) (right : c ≠ 0 ∨ u ≠ 0)
    (lead : leading b v c u = 0) (trail : trailing b v c u = 0) :
    center a b v c u ≠ 0 := by
  have l := sub_eq_zero.mp lead
  have t := sub_eq_zero.mp trail
  have nz : v*c ≠ 0 := by
    intro h
    have h' := t.symm.trans h
    rcases mul_eq_zero.mp h with hv | hc
    · have hb := left.resolve_right (not_not.mpr hv)
      have hu := (mul_eq_zero.mp h').resolve_right hb
      rw [hv, zero_mul] at l
      exact mul_ne_zero hb (right.resolve_right (not_not.mpr hu)) l
    · have hu := right.resolve_left (not_not.mpr hc)
      have hb := (mul_eq_zero.mp h').resolve_left hu
      rw [hb, zero_mul] at l
      exact mul_ne_zero (left.resolve_left (not_not.mpr hb)) hu l.symm
  have sq : (b*c)^2 = (v*c)^2 := by
    calc
      _ = b*c*(v*u) := by rw [← l, _root_.sq]
      _ = v*c*(u*b) := by ring
      _ = _ := by rw [← t, _root_.sq]
  intro h
  rw [center, ← l, ← t] at h
  apply mul_ne_zero good (pow_ne_zero 4 nz)
  linear_combination (a^2*(v*c)^2 - 8*(v*c)*(b*c)) * h + 64*(v*c)^2 * sq

theorem step_coprime (good : IsUnit (a^4 - 64)) (left : IsCoprime b v) (right : IsCoprime c u)
    (rel : x * numerator a b v c u x = trailing b v c u ^ 2) :
    IsCoprime (leading b v c u) (numerator a b v c u x) := by
  apply coprime_of_field_tests
  intro F inst φ hl hn
  have ht := congrArg φ rel
  rw [map_mul, hn, mul_zero, map_pow] at ht
  have zero := eq_zero_of_pow_eq_zero ht.symm
  rw [numerator, map_sub, map_mul, map_pow, hl, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hn
  apply center_ne_zero (a := φ a) (by simpa only [map_sub, map_pow, map_ofNat] using (good.map φ).ne_zero)
    (left.map φ).ne_zero_or_ne_zero (right.map φ).ne_zero_or_ne_zero
  · simpa only [leading, map_sub, map_mul] using hl
  · simpa only [trailing, map_sub, map_mul] using zero
  · simpa only [center, map_add, map_mul, map_ofNat, map_pow] using hn

#print axioms center_ne_zero
#print axioms step_coprime

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
