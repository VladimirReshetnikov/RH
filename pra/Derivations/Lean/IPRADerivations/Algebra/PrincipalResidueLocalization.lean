import IPRADerivations.Algebra.PrincipalLocalDomain
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # A normal local domain with prescribed residue field

Localize a domain with a principal residue kernel. A map out of
the original domain extends whenever it makes all elements
congruent to one modulo the kernel invertible. -/

set_option autoImplicit false

universe u v

namespace LeanProofs.IPRA.Algebra

variable {R : Type u} {K : Type*} [CommRing R] [Field K]

theorem units_of_principal_residue {T : Type*} [CommRing T]
    (π : R →+* K) (surj : Function.Surjective π) {t : R}
    (kernel : ∀ x, π x = 0 → t ∣ x)
    (f : R →+* T) (units : ∀ x, IsUnit (1 + f t * f x))
    (a : R) (ha : π a ≠ 0) : IsUnit (f a) := by
  obtain ⟨b, hb⟩ := surj (π a)⁻¹
  obtain ⟨x, eq⟩ := kernel (a*b-1) (by rw [map_sub, map_mul, hb, mul_inv_cancel₀ ha, map_one, sub_self])
  have h := units x
  rw [← map_mul, ← eq, map_sub, map_one, map_mul, add_sub_cancel] at h
  exact isUnit_of_mul_isUnit_left h

theorem principal_residue_localization [IsDomain R] [CharZero R] [IsNoetherianRing R]
    (π : R →+* K) (surj : Function.Surjective π) {t : R} (zero : π t = 0)
    (kernel : ∀ x, π x = 0 → t ∣ x) :
    ∃ (L : Type u) (_ : CommRing L) (_ : IsDomain L) (_ : CharZero L) (_ : IsLocalRing L)
      (_ : IsIntegrallyClosed L) (ι : R →+* L) (χ : L →+* K) (_ : IsLocalHom χ),
      (∀ x, χ (ι x) = π x) ∧ (∀ x, χ x = 0 → ι t ∣ x) ∧
        ∀ {T : Type v} [CommRing T] (f : R →+* T), (∀ x, IsUnit (1 + f t * f x)) →
          ∃ φ : L →+* T, ∀ x, φ (ι x) = f x := by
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
  let χ : L →+* K := IsLocalization.lift unit
  have extend (x : R) : χ (ι x) = π x := IsLocalization.lift_eq unit x
  haveI : IsNoetherianRing L := by
    apply noetherian_of_fractions ι
    intro x
    obtain ⟨⟨a, b⟩, eq⟩ := IsLocalization.surj I.primeCompl x
    exact ⟨b, a, IsLocalization.map_units L b, (mul_comm _ _).trans eq⟩
  haveI : IsLocalHom χ := by
    constructor
    intro x hx
    obtain ⟨⟨a, b⟩, eq⟩ := IsLocalization.surj I.primeCompl x
    apply isUnit_of_mul_isUnit_left (y := ι b)
    rw [eq]
    apply (IsLocalization.AtPrime.isUnit_to_map_iff L I a).mpr
    change π a ≠ 0
    rw [← extend, ← eq, map_mul]
    exact (hx.mul ((IsLocalization.map_units L b).map χ)).ne_zero
  have ker (x : L) (hx : χ x = 0) : ι t ∣ x := by
    obtain ⟨⟨a, b⟩, eq⟩ := IsLocalization.surj I.primeCompl x
    apply (IsLocalization.map_units L b).dvd_mul_right.mp
    rw [eq]
    exact map_dvd ι (kernel a (by rw [← extend, ← eq, map_mul, hx, zero_mul]))
  have normal := normal_of_principal_residue χ ((extend t).trans zero) ker
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, normal, ι, χ,
    inferInstance, extend, ker, ?_⟩
  intro T _ f units
  have u (b : I.primeCompl) := units_of_principal_residue π surj kernel f units b b.property
  exact ⟨IsLocalization.lift u, IsLocalization.lift_eq u⟩

#print axioms units_of_principal_residue
#print axioms principal_residue_localization

end LeanProofs.IPRA.Algebra
