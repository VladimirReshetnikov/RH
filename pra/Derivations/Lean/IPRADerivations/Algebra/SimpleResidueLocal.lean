import IPRADerivations.Algebra.SimpleResidueKernel
import IPRADerivations.Algebra.PrincipalLocalDomain
import Mathlib.RingTheory.Polynomial.Basic

/-! # A simple local presentation yields a normal domain -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.SimpleResiduePresentation

open Polynomial

variable {L : Type*} [CommRing L] [IsLocalRing L] {p : ℕ} [Fact p.Prime]
  {π : L →+* ZMod p} (s : SimpleResiduePresentation π)

include s

theorem local_kernel : ∀ x, π x = 0 → (p : L) ∣ x :=
  s.kernel_prime (unit_of_residue π)

theorem noetherian : IsNoetherianRing L := by
  apply noetherian_of_fractions (aeval (R := ℤ) s.gen).toRingHom
  intro x
  obtain ⟨B, A, hb, hx⟩ := s.clear x
  exact ⟨B, A, unit_of_residue π _ hb, hx⟩

theorem normal [IsDomain L] : IsIntegrallyClosed L := by
  haveI := s.noetherian
  exact normal_of_principal_residue π (by rw [map_natCast, ZMod.natCast_self]) s.local_kernel

#print axioms local_kernel
#print axioms noetherian
#print axioms normal

end LeanProofs.IPRA.Algebra.SimpleResiduePresentation
