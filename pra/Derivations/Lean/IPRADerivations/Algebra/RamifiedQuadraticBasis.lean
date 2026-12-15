import IPRADerivations.Algebra.QuadraticSpanLift
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Field.ZMod

/-! # A quadratic extension ramified at the chosen prime

In a normal domain with residue kernel (p), a square root of −p
is independent of 1. Adjoining it replaces (p) by (y) as the
kernel of the extended residue map. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

variable {L M : Type*} [CommRing L] [CommRing M] {p : ℕ}

structure RamifiedQuadraticBasis (π : L →+* ZMod p) (ι : L →+* M) (y : M) : Prop where
  kernel : ∀ x, π x = 0 → (p : L) ∣ x
  inj : Function.Injective ι
  square : y^2 = -(p : M)
  span : ∀ x, ∃ a b, x = ι a + y * ι b

namespace RamifiedQuadraticBasis

variable [IsDomain L] [IsIntegrallyClosed L] [CharZero L]
  {π : L →+* ZMod p} {ι : L →+* M} {y : M} (s : RamifiedQuadraticBasis π ι y)

theorem norm_zero (hp : p.Prime) (kernel : ∀ x, π x = 0 → (p : L) ∣ x)
    {a b : L} (eq : a^2 = b^2 * -(p : L)) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · exact ⟨sq_eq_zero_iff.mp (by simpa [hb] using eq), hb⟩
  obtain ⟨t, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).mp
    (show b^2 ∣ a^2 from ⟨_, eq⟩)
  rw [mul_pow] at eq
  have ht := mul_left_cancel₀ (pow_ne_zero 2 hb) eq
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, rfl⟩ := kernel t (sq_eq_zero_iff.mp (by
    rw [← map_pow, ht, map_neg, map_natCast, ZMod.natCast_self, neg_zero]))
  have bad : (p : L) * c^2 = -1 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : L) ≠ 0)
    rw [← mul_assoc, ← sq, ← mul_pow, ht, mul_neg_one]
  have impossible := congrArg π bad
  simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_neg, map_one] at impossible
  exact (neg_ne_zero.mpr one_ne_zero impossible.symm).elim

include s

theorem independent (hp : p.Prime) : ∀ a b, ι a + y * ι b = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  apply norm_zero hp s.kernel
  apply s.inj
  rw [map_pow, map_mul, map_pow, map_neg, map_natCast, eq_neg_iff_add_eq_zero.mpr h,
    neg_sq, mul_pow, s.square, mul_comm]

theorem lift (hp : p.Prime) {T : Type*} [CommRing T] (τ : L →+* T)
    {z : T} (dst : z^2 = -(p : T)) :
    ∃ φ : M →+* T, (∀ a, φ (ι a) = τ a) ∧ φ y = z :=
  lift_quadratic_span ι τ (u := -(p : L)) (by simpa using s.square)
    (by simpa using dst) (s.independent hp) s.span

theorem residue (hp : p.Prime) :
    ∃ χ : M →+* ZMod p, (∀ a, χ (ι a) = π a) ∧ χ y = 0 ∧ (∀ x, χ x = 0 → y ∣ x) := by
  obtain ⟨χ, base, zero⟩ := s.lift hp π (z := 0) (by simp)
  refine ⟨χ, base, zero, ?_⟩
  intro x hx
  obtain ⟨a, b, rfl⟩ := s.span x
  rw [map_add, base, map_mul, zero, zero_mul, add_zero] at hx
  obtain ⟨c, rfl⟩ := s.kernel a hx
  refine ⟨ι b - y * ι c, ?_⟩
  rw [map_mul, map_natCast, mul_sub, ← mul_assoc, ← sq, s.square]
  ring

#print axioms norm_zero
#print axioms independent
#print axioms lift
#print axioms residue

end RamifiedQuadraticBasis
end LeanProofs.IPRA.Algebra
