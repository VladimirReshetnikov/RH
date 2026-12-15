import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Field.ZMod

/-! # Reducing an adjoined root modulo a principal ideal

A surjection with principal kernel induces a surjection on the
two root algebras with the same kernel generator. No condition
on the polynomial is needed for the reduction itself. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

theorem adjoin_root_reduction {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (surj : Function.Surjective π) (t : R)
    (ker : ∀ x, π x = 0 → t ∣ x) (F : R[X]) :
    let G := F.map π
    let ρ := AdjoinRoot.map π F G (dvd_refl _)
    Function.Surjective ρ ∧ ∀ x, ρ x = 0 → AdjoinRoot.of F t ∣ x := by
  intro G ρ
  have lift := Polynomial.map_surjective π surj
  have comm : ρ.comp (AdjoinRoot.mk F) = (AdjoinRoot.mk G).comp (mapRingHom π) := by
    apply Polynomial.ringHom_ext
    · intro x
      change ρ (AdjoinRoot.mk F (C x)) = AdjoinRoot.mk G ((C x).map π)
      rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.mk_C]
      exact AdjoinRoot.map_of _ _ _ _ _
    · change ρ (AdjoinRoot.mk F X) = AdjoinRoot.mk G (X.map π)
      rw [map_X, AdjoinRoot.mk_X, AdjoinRoot.mk_X]
      exact AdjoinRoot.map_root _ _ _ _
  have read (P : R[X]) : ρ (AdjoinRoot.mk F P) = AdjoinRoot.mk G (P.map π) :=
    DFunLike.congr_fun comm P
  constructor
  · intro y
    obtain ⟨A, rfl⟩ := AdjoinRoot.mk_surjective y
    obtain ⟨B, rfl⟩ := lift A
    exact ⟨_, read B⟩
  · intro x hx
    obtain ⟨A, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [read, AdjoinRoot.mk_eq_zero] at hx
    obtain ⟨B, eq⟩ := hx
    obtain ⟨Q, rfl⟩ := lift B
    have vanish : (A - F * Q).map π = 0 := by rw [Polynomial.map_sub, Polynomial.map_mul, eq, sub_self]
    have div : C t ∣ A - F * Q := by
      apply (C_dvd_iff_dvd_coeff _ _).mpr
      intro i
      apply ker
      rw [← coeff_map, vanish, coeff_zero]
    have h := map_dvd (AdjoinRoot.mk F) div
    rwa [AdjoinRoot.mk_C, map_sub, map_mul, AdjoinRoot.mk_eq_zero.mpr (dvd_refl F),
      zero_mul, sub_zero] at h

theorem adjoin_root_prime_reduction {p : ℕ} [Fact p.Prime] {F : ℤ[X]}
    (monic : F.Monic) (irr : Irreducible (F.map (Int.castRingHom (ZMod p)))) :
    IsDomain (AdjoinRoot F) ∧ CharZero (AdjoinRoot F) ∧
      ∃ (K : Type) (_ : Field K) (_ : CharP K p) (π : AdjoinRoot F →+* K),
        Function.Surjective π ∧ ∀ x, π x = 0 → (p : AdjoinRoot F) ∣ x := by
  let f := Int.castRingHom (ZMod p)
  let G := F.map f
  haveI : Fact (Irreducible G) := ⟨irr⟩
  have prime := (monic.irreducible_of_irreducible_map f F irr).prime
  have deg : F.degree ≠ 0 := by
    intro h
    have d : F.natDegree = 0 := by simp [natDegree, h]
    exact prime.not_unit ((monic.natDegree_eq_zero.mp d).symm ▸ isUnit_one)
  refine ⟨AdjoinRoot.isDomain_of_prime prime, ?_, AdjoinRoot G, inferInstance,
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of G) p (Fact.out : p.Prime).ne_zero,
    AdjoinRoot.map f F G (dvd_refl _), ?_⟩
  · constructor
    intro i j h
    exact Nat.cast_injective (R := ℤ)
      (AdjoinRoot.of.injective_of_degree_ne_zero deg (by rw [map_natCast, map_natCast, h]))
  · have ker : ∀ x, f x = 0 → (p : ℤ) ∣ x :=
      fun x => (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp
    have h := adjoin_root_reduction f (ZMod.ringHom_surjective f) (p : ℤ) ker F
    simpa only [map_natCast] using h

#print axioms adjoin_root_reduction
#print axioms adjoin_root_prime_reduction

end LeanProofs.IPRA.Algebra
