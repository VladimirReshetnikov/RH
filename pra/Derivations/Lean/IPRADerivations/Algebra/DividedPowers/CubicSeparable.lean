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

#print axioms H_coprime

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
