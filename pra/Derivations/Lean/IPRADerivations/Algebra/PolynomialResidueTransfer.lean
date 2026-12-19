import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Transfer a polynomial equality along two reductions

If the first reduction detects divisibility by z and the second
kills z, any coefficient equality in the first target also holds
in the second. Neither target has to embed into the other. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {z : R}

theorem polynomial_residue_transfer (ρ : R →+* S) (φ : R →+* T)
    (kernel : ∀ x, ρ x = 0 → z ∣ x) (zero : φ z = 0)
    {V W : R[X]} (eq : V.map ρ = W.map ρ) : V.map φ = W.map φ := by
  ext i
  rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub]
  have h : ρ (V.coeff i - W.coeff i) = 0 := by
    rw [map_sub, ← coeff_map, ← coeff_map, eq, sub_self]
  obtain ⟨y, hy⟩ := kernel _ h
  rw [hy, map_mul, zero, zero_mul]

/-- A normalized lift of 1 differs from 1 by a multiple of the
kernel generator with zero constant term. -/
theorem polynomial_residue_one_factor [IsDomain R] (ρ : R →+* S)
    (kernel : ∀ x, ρ x = 0 → z ∣ x) (nz : z ≠ 0) {P : R[X]}
    (initial : P.coeff 0 = 1) (den : P.map ρ = 1) :
    ∃ Q : R[X], Q.coeff 0 = 0 ∧ P = 1 + C z * Q := by
  have div : C z ∣ P - 1 := by
    apply (C_dvd_iff_dvd_coeff _ _).2
    intro i
    apply kernel
    rw [← coeff_map, Polynomial.map_sub, den, Polynomial.map_one, sub_self, coeff_zero]
  obtain ⟨Q, eq⟩ := div
  have zero := congrArg (fun F : R[X] => F.coeff 0) eq
  simp only [coeff_sub, initial, AddMonoidAlgebra.coeff_one_zero, sub_self, coeff_C_mul] at zero
  exact ⟨Q, (mul_eq_zero.mp zero.symm).resolve_left nz,
    (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)⟩

#print axioms polynomial_residue_one_factor
#print axioms polynomial_residue_transfer

end LeanProofs.IPRA.Algebra
