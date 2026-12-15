import IPRADerivations.Algebra.SimpleResiduePresentation
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! # Localizing a simple presentation at the selected residue

Clear fractions twice, first in the localization and then among
the polynomial values in the original ring. The same polynomial
and simple residue root work after localization. -/

set_option autoImplicit false

universe u

namespace LeanProofs.IPRA.Algebra.SimpleResiduePresentation

open Polynomial

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {π : R →+* ZMod p}
  (s : SimpleResiduePresentation π)

include s

theorem transfer {L : Type*} [CommRing L] (ι : R →+* L) (χ : L →+* ZMod p)
    (inj : Function.Injective ι) (extend : ∀ x, χ (ι x) = π x)
    (frac : ∀ z, ∃ x y, π y ≠ 0 ∧ z * ι y = ι x) :
    Nonempty (SimpleResiduePresentation χ) := by
  have read (A : ℤ[X]) : aeval (ι s.gen) A = ι (aeval s.gen A) :=
    aeval_algHom_apply ι.toIntAlgHom s.gen A
  refine ⟨⟨ι s.gen, s.relation, ?_, ?_, ?_, ?_⟩⟩
  · rw [read, s.root, map_zero]
  · rw [read, extend]
    exact s.simple
  · intro A h
    rw [read, ← map_zero ι] at h
    exact s.kernel _ (inj h)
  · intro z
    obtain ⟨x, y, hy, hz⟩ := frac z
    obtain ⟨B, A, hb, ha⟩ := s.clear x
    obtain ⟨D, C, hd, hc⟩ := s.clear y
    refine ⟨B*C, A*D, ?_, ?_⟩
    · rw [read, extend, map_mul, ← hc, map_mul, map_mul]
      exact mul_ne_zero hb (mul_ne_zero hd hy)
    · simp only [read, map_mul, ← ha, ← hc, ← hz]
      ring

theorem localize [IsDomain R] [CharZero R] :
    ∃ (L : Type u) (_ : CommRing L) (_ : IsDomain L) (_ : CharZero L) (_ : IsLocalRing L)
      (ι : R →+* L) (χ : L →+* ZMod p),
      (∀ x, χ (ι x) = π x) ∧ Nonempty (SimpleResiduePresentation χ) := by
  let I := RingHom.ker π
  haveI : I.IsPrime := RingHom.ker_isPrime π
  let L := Localization.AtPrime I
  let ι := algebraMap R L
  have inj : Function.Injective ι := IsLocalization.injective L I.primeCompl_le_nonZeroDivisors
  haveI : CharZero L := by
    constructor
    intro a b h
    exact Nat.cast_injective (R := R) (inj (by rw [map_natCast, map_natCast, h]))
  have unit (b : I.primeCompl) : IsUnit (π b) := isUnit_iff_ne_zero.mpr b.property
  let χ : L →+* ZMod p := IsLocalization.lift unit
  have extend (x : R) : χ (ι x) = π x := IsLocalization.lift_eq unit x
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ι, χ, extend,
    s.transfer ι χ inj extend ?_⟩
  intro z
  obtain ⟨⟨a, b⟩, eq⟩ := IsLocalization.surj I.primeCompl z
  exact ⟨a, b, b.property, eq⟩

#print axioms transfer
#print axioms localize

end LeanProofs.IPRA.Algebra.SimpleResiduePresentation
