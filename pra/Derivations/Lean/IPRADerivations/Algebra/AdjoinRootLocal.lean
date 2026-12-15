import IPRADerivations.Algebra.AdjoinRootReduction
import IPRADerivations.Algebra.PrincipalResidueLocalization

/-! # Local integral model at a polynomial irreducible modulo p

The localized generator maps to any specified root for which
one plus p times each polynomial value is invertible. -/

set_option autoImplicit false

universe u

namespace LeanProofs.IPRA.Algebra

open Polynomial

theorem adjoin_root_local {p : ℕ} [Fact p.Prime] {F : ℤ[X]}
    (monic : F.Monic) (irr : Irreducible (F.map (Int.castRingHom (ZMod p)))) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p)
      (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : CharZero L) (_ : IsLocalRing L)
      (_ : IsIntegrallyClosed L) (χ : L →+* K) (_ : IsLocalHom χ) (v : L),
      (∀ x, χ x = 0 → (p : L) ∣ x) ∧ aeval v F = 0 ∧
        ∀ {T : Type u} [CommRing T] (a : T), aeval a F = 0 →
          (∀ P : ℤ[X], IsUnit (1 + p * aeval a P)) → ∃ φ : L →+* T, φ v = a := by
  obtain ⟨dom, char, K, field, ch, π, surj, kernel⟩ := adjoin_root_prime_reduction monic irr
  have zero : π (p : AdjoinRoot F) = 0 := by rw [map_natCast, CharP.cast_eq_zero K p]
  obtain ⟨L, ringL, domL, charL, loc, normal, ι, χ, localχ, _, ker, lift⟩ :=
    principal_residue_localization.{0,u} π surj zero kernel
  rw [map_natCast] at ker
  let v := AdjoinRoot.root F
  refine ⟨K, field, ch, L, ringL, domL, charL, loc, normal, χ, localχ, ι v, ker, ?_, ?_⟩
  · have eq : aeval (ι v) F = ι (aeval v F) := aeval_algHom_apply ι.toIntAlgHom v F
    rw [eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero.mpr (dvd_refl F), map_zero]
  · intro T _ a ha unit
    rw [aeval_def] at ha
    let f := AdjoinRoot.lift (algebraMap ℤ T) a ha
    have h (x : AdjoinRoot F) : IsUnit (1 + f p * f x) := by
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [map_natCast]
      exact unit P
    obtain ⟨φ, extend⟩ := lift f h
    exact ⟨φ, (extend v).trans (AdjoinRoot.lift_root ha)⟩

#print axioms adjoin_root_local

end LeanProofs.IPRA.Algebra
