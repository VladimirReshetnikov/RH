import IPRADerivations.Algebra.SimpleResiduePresentation
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Simple presentations from integral generators

Any monic relation with nonvanishing derivative certifies the
minimal polynomial at the selected residue. Irreducibility of
the supplied relation is unnecessary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.SimpleResiduePresentation

open Polynomial

variable {L : Type*} [CommRing L] [IsDomain L] [CharZero L]
  {p : ℕ} {π : L →+* ZMod p} {g : L} {F : ℤ[X]}

theorem of_monic (monic : F.Monic) (root : aeval g F = 0)
    (simple : π (aeval g F.derivative) ≠ 0)
    (clear : ∀ x : L, ∃ B A : ℤ[X], π (aeval g B) ≠ 0 ∧ aeval g B * x = aeval g A) :
    Nonempty (SimpleResiduePresentation π) := by
  have integral : IsIntegral ℤ g := ⟨F, monic, root⟩
  refine ⟨⟨g, minpoly ℤ g, minpoly.aeval ℤ g, ?_,
    fun _ h => minpoly.isIntegrallyClosed_dvd integral h, clear⟩⟩
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd integral root
  intro h
  apply simple
  rw [hQ, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero,
    map_mul, h, zero_mul]

theorem of_generator [Fact p.Prime] (monic : F.Monic) (root : aeval g F = 0)
    (simple : π (aeval g F.derivative) ≠ 0) (gen : Algebra.adjoin ℤ {g} = ⊤) :
    Nonempty (SimpleResiduePresentation π) := by
  apply of_monic monic root simple
  intro x
  rw [Algebra.adjoin_singleton_eq_range_aeval] at gen
  obtain ⟨A, hA⟩ := show x ∈ (aeval (R := ℤ) g).range from by rw [gen]; trivial
  exact ⟨1, A, by simp, by rw [map_one, one_mul]; exact hA.symm⟩

#print axioms of_monic
#print axioms of_generator

end LeanProofs.IPRA.Algebra.SimpleResiduePresentation
