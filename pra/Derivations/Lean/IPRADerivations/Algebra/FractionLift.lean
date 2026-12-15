import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

/-! # Extending a ring map across denominators

The map f need not be injective. A second map g that kills its
kernel extends uniquely if every element can be cleared into the
image of f by a denominator whose g-image is a unit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

variable {R L T : Type*} [CommRing R] [CommRing L] [CommRing T]

theorem lift_fractions (f : R →+* L) (g : R →+* T)
    (kill : ∀ x, f x = 0 → g x = 0)
    (clear : ∀ x : L, ∃ d a : R, IsUnit (g d) ∧ f d * x = f a) :
    ∃! φ : L →+* T, ∀ a, φ (f a) = g a := by
  choose d A hd h using clear
  have divide (x : L) : ∃ y : T, g (d x) * y = g (A x) := by
    obtain ⟨j, hj⟩ := (hd x).exists_right_inv
    exact ⟨j * g (A x), by rw [← mul_assoc, hj, one_mul]⟩
  choose u hu using divide
  have read (x : L) (n a : R) (ha : f n * x = f a) : g n * u x = g a := by
    have cross : f (n*A x - d x*a) = 0 := by
      rw [map_sub, map_mul, map_mul, ← ha, ← h]
      ring
    have eq := kill _ cross
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at eq
    apply (hd x).mul_left_cancel
    rw [mul_left_comm, hu, eq]
  have image (a : R) : u (f a) = g a := by
    simpa using read (f a) 1 a (by simp)
  have mul (x y : L) : u (x*y) = u x * u y := by
    apply ((hd x).mul (hd y)).mul_left_cancel
    rw [← map_mul, read _ _ (A x * A y) (by rw [map_mul, map_mul, ← h, ← h]; ring),
      map_mul, ← hu, ← hu, map_mul]
    ring
  have add (x y : L) : u (x+y) = u x + u y := by
    apply ((hd x).mul (hd y)).mul_left_cancel
    rw [← map_mul, read _ _ (d y*A x + d x*A y) (by
          rw [map_add, map_mul, map_mul, map_mul, ← h, ← h]; ring),
      map_add, map_mul, map_mul, ← hu, ← hu, map_mul]
    ring
  refine ⟨{ toFun := u, map_one' := by simpa using image 1
            map_zero' := by simpa using image 0
            map_add' := add, map_mul' := mul }, image, ?_⟩
  intro ψ hψ
  ext x
  change ψ x = u x
  apply (hd x).mul_left_cancel
  rw [hu, ← hψ, ← map_mul, h, hψ]

#print axioms lift_fractions

end LeanProofs.IPRA.Algebra
