import IPRADerivations.Algebra.PrincipalResidueDigits
import Mathlib.Tactic.Ring

/-! # Lifting a principal residue map to a nilpotent thickening

Choose a polynomial representative for each element. Transfer of
divisibility makes evaluation independent of the representatives
and gives a unique ring map with the prescribed generator image. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.PrincipalResidue

open Polynomial

variable {L T : Type*} [CommRing L] [IsDomain L] [CommRing T] {p : ℕ} [NeZero p]
  {y : L} {z : T}

theorem exists_lift (π : L →+* ZMod p) (kernel : ∀ x, π x = 0 → y ∣ x)
    (zero : π y = 0) (nz : y ≠ 0) (F : ℤ[X])
    (src : y * aeval y F = p) (dst : z * aeval z F = p) (nil : IsNilpotent z) :
    ∃ φ : L →+* T, φ y = z := by
  obtain ⟨N, hn⟩ := nil
  choose A h using digits π kernel N
  let f (x : L) := aeval z (A x)
  have read (x : L) (B : ℤ[X]) (hb : y^N ∣ x - aeval y B) : f x = aeval z B := by
    have hsub : y^N ∣ aeval y (A x - B) := by
      rw [map_sub, show aeval y (A x) - aeval y B = (x - aeval y B) - (x - aeval y (A x)) by ring]
      exact dvd_sub hb (h x)
    have dz := transfer π zero nz F src dst N _ hsub
    rw [hn, zero_dvd_iff, map_sub] at dz
    exact sub_eq_zero.mp dz
  have add (x w : L) : f (x + w) = f x + f w := by
    refine (read _ (A x + A w) ?_).trans (map_add _ _ _)
    rw [map_add, add_sub_add_comm]
    exact dvd_add (h x) (h w)
  have mul (x w : L) : f (x * w) = f x * f w := by
    refine (read _ (A x * A w) ?_).trans (map_mul _ _ _)
    rw [map_mul, show x*w - aeval y (A x) * aeval y (A w) =
      (x - aeval y (A x)) * w + aeval y (A x) * (w - aeval y (A w)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h x) _) (dvd_mul_of_dvd_right (h w) _)
  exact ⟨{ toFun := f
           map_one' := (read 1 1 (by simp)).trans (map_one _)
           map_zero' := (read 0 0 (by simp)).trans (map_zero _)
           map_add' := add
           map_mul' := mul }, (read y X (by simp)).trans (aeval_X z)⟩

omit [IsDomain L] in
theorem lift_unique (π : L →+* ZMod p) (kernel : ∀ x, π x = 0 → y ∣ x)
    (nil : IsNilpotent z) {φ ψ : L →+* T} (hφ : φ y = z) (hψ : ψ y = z) :
    φ = ψ := by
  obtain ⟨N, hn⟩ := nil
  have agree (f : L →+* T) (hf : f y = z) (x : L) (A : ℤ[X])
      (h : y^N ∣ x - aeval y A) : f x = aeval z A := by
    have eq := map_dvd f h
    rw [map_pow, hf, hn, zero_dvd_iff, map_sub, sub_eq_zero] at eq
    rw [eq, ← hf]
    exact (aeval_algHom_apply (f.toIntAlgHom) y A).symm
  ext x
  obtain ⟨A,h⟩ := digits π kernel N x
  exact (agree φ hφ x A h).trans (agree ψ hψ x A h).symm

theorem lift_prime (π : L →+* ZMod p) (kernel : ∀ x, π x = 0 → (p : L) ∣ x)
    (nz : (p : L) ≠ 0) (nil : IsNilpotent (p : T)) : Nonempty (L →+* T) := by
  obtain ⟨φ, _⟩ := exists_lift π kernel (by simp) nz 1 (by simp) (by simp) nil
  exact ⟨φ⟩

theorem lift_negative_square (π : L →+* ZMod p) (kernel : ∀ x, π x = 0 → y ∣ x)
    (zero : π y = 0) (nz : y ≠ 0) (src : y^2 = -(p : L)) (dst : z^2 = -(p : T))
    (nil : IsNilpotent (p : T)) : ∃ φ : L →+* T, φ y = z := by
  have nilZ : IsNilpotent z := by
    obtain ⟨k, hk⟩ := nil
    exact ⟨2*k, by rw [pow_mul, dst, neg_pow, hk, mul_zero]⟩
  exact exists_lift π kernel zero nz (-X) (by simp [← sq, src]) (by simp [← sq, dst]) nilZ

#print axioms lift_prime
#print axioms lift_negative_square
#print axioms exists_lift
#print axioms lift_unique

end LeanProofs.IPRA.Algebra.PrincipalResidue
