import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

/-! # Extending a homomorphism along a quadratic basis

Given a basis 1, y with y² in the base ring, a choice of square
root in the target determines the image of every element. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

variable {L M T : Type*} [CommRing L] [CommRing M] [CommRing T]

theorem lift_quadratic_span (ι : L →+* M) (τ : L →+* T) {y : M} {z : T} {u : L}
    (src : y^2 = ι u) (dst : z^2 = τ u)
    (basis : ∀ a b, ι a + y * ι b = 0 → a = 0 ∧ b = 0)
    (span : ∀ x, ∃ a b, x = ι a + y * ι b) :
    ∃ φ : M →+* T, (∀ a, φ (ι a) = τ a) ∧ φ y = z := by
  choose a b h using span
  let f (x : M) := τ (a x) + z * τ (b x)
  have read (x : M) (r s : L) (hx : x = ι r + y * ι s) : f x = τ r + z * τ s := by
    have eq := basis (a x - r) (b x - s) (by
      rw [map_sub, map_sub, mul_sub, sub_add_sub_comm, ← h, ← hx, sub_self])
    unfold f
    rw [sub_eq_zero.mp eq.1, sub_eq_zero.mp eq.2]
  have base (r : L) : f (ι r) = τ r := by
    simpa using read (ι r) r 0 (by simp)
  have add (x w : M) : f (x+w) = f x + f w := by
    rw [read _ (a x + a w) (b x + b w) (by
      rw [map_add, map_add, mul_add, add_add_add_comm, ← h, ← h])]
    rw [map_add, map_add, mul_add, add_add_add_comm]
  have mul (x w : M) : f (x*w) = f x * f w := by
    rw [read _ (a x*a w + u*b x*b w) (a x*b w + a w*b x) (by
      simp only [map_add, map_mul, ← src]
      exact (congrArg₂ (· * ·) (h x) (h w)).trans (by ring))]
    simp only [map_add, map_mul, ← dst, f]
    ring
  refine ⟨{ toFun := f, map_zero' := by simpa using base 0
            map_one' := by simpa using base 1
            map_add' := add, map_mul' := mul }, base, ?_⟩
  change f y = z
  simpa using read y 0 1 (by simp)

#print axioms lift_quadratic_span

end LeanProofs.IPRA.Algebra
