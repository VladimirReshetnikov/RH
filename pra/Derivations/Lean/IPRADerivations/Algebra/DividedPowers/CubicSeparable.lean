import IPRADerivations.Algebra.PolynomialHomogeneousCoprime
import IPRADerivations.Algebra.DividedPowers.OddMap

/-! # Separability of the translated velocity cubic

Test for a common zero of the cubic and its derivative in every
field image. A nonzero common root must have square one and then
the discriminant factor a⁴ − 64 vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

private theorem cubic_field {F : Type*} [Field F] {a x : F}
    (two : (2 : F) ≠ 0) (good : a^4 - 64 ≠ 0) (root : H a x = 0) : 2 * K a x ≠ 0 := by
  intro zero
  have slope := (mul_eq_zero.mp zero).resolve_left two
  unfold H at root
  unfold K at slope
  have nz : x ≠ 0 := by
    intro hx
    simp [hx, two] at slope
  have quad : 4 + 4*x^2 + a^2*x = 0 := by
    apply mul_left_cancel₀ nz
    linear_combination root
  have sqx : x^2 = 1 := by
    apply mul_left_cancel₀ two
    linear_combination slope - quad
  rw [sqx] at quad
  have lin : a^2*x + 8 = 0 := by linear_combination quad
  apply good
  linear_combination (a^2*x - 8) * lin - a^4 * sqx

theorem H_coprime {R : Type*} [CommRing R] {a : R}
    (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64)) :
    IsCoprime (H (C a) X) (derivative (H (C a) X)) := by
  rw [H_derivative]
  apply coprime_of_field_tests
  intro F inst f root
  let g := f.comp C
  have u : (2 : F) ≠ 0 := by simpa only [map_ofNat] using (two.map g).ne_zero
  have v : f (C a) ^ 4 - 64 ≠ 0 := by
    simpa only [map_sub, map_pow, map_ofNat, g, RingHom.comp_apply] using (good.map g).ne_zero
  simp only [H, map_add, map_pow, map_mul, map_ofNat] at root
  simp only [K, map_add, map_pow, map_mul, map_ofNat]
  exact cubic_field u v root

private theorem cubic_field_homogeneous {F : Type*} [Field F] {a v q : F}
    (two : (2 : F) ≠ 0) (good : a^4 - 64 ≠ 0) (cop : q ≠ 0 ∨ v ≠ 0)
    (root : oddCubic a v q = 0) : 2 * oddSlope a v q ≠ 0 := by
  have nz : q ≠ 0 := by
    intro zero
    have nv := cop.resolve_left (not_not.mpr zero)
    have four : (4 : F) ≠ 0 := by rw [show (4 : F) = 2*2 by ring]; exact mul_ne_zero two two
    simp [oddCubic, zero, nv, four] at root
  let x := v / q^2
  have eq : v = x * q^2 := (div_mul_cancel₀ v (pow_ne_zero 2 nz)).symm
  rw [eq] at root ⊢
  unfold oddCubic at root
  have r : H a x = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 nz)
    unfold H
    linear_combination root
  intro zero
  unfold oddSlope at zero
  apply cubic_field two good r
  apply mul_left_cancel₀ (pow_ne_zero 4 nz)
  unfold K
  linear_combination zero

theorem odd_cubic_coprime {R : Type*} [CommRing R] {a : R} {P V : R[X]}
    (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64)) (cop : IsCoprime P V) :
    IsCoprime (oddCubic (C a) V P) (2 * oddSlope (C a) V P) := by
  apply coprime_of_field_tests
  intro F inst f root
  let g := f.comp C
  have u : (2 : F) ≠ 0 := by simpa only [map_ofNat] using (two.map g).ne_zero
  have v : f (C a) ^ 4 - 64 ≠ 0 := by
    simpa only [map_sub, map_pow, map_ofNat, g, RingHom.comp_apply] using (good.map g).ne_zero
  simp only [oddCubic, map_add, map_pow, map_mul, map_ofNat] at root
  simp only [oddSlope, map_add, map_pow, map_mul, map_ofNat]
  exact cubic_field_homogeneous u v (cop.map f).ne_zero_or_ne_zero root

#print axioms odd_cubic_coprime
#print axioms H_coprime

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
