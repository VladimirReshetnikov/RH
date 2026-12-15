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

#print axioms polynomial_residue_transfer

end LeanProofs.IPRA.Algebra
