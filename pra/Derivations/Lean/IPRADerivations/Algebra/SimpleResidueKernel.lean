import IPRADerivations.Algebra.SimpleResiduePresentation
import Mathlib.Algebra.Polynomial.Div

/-! # The kernel at a simple residue root

At the selected local ring, the divided difference of the defining
polynomial at the generator and a residue digit is a unit. Hence the
generator equals its digit modulo (p), as does every fraction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.SimpleResiduePresentation

open Polynomial

variable {L : Type*} [CommRing L] {p : ℕ} {π : L →+* ZMod p}
  (s : SimpleResiduePresentation π)

include s

theorem kernel_prime [NeZero p] (units : ∀ u, π u ≠ 0 → IsUnit u) :
    ∀ x, π x = 0 → (p : L) ∣ x := by
  let a : ℤ := (π s.gen).val
  have digit : (a : ZMod p) = π s.gen := by
    unfold a
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have value (P : ℤ[X]) (h : π (aeval s.gen P) = 0) : (p : L) ∣ (↑(P.eval a) : L) := by
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((s.residue_eval digit P).trans h)
    simpa only [Int.cast_natCast] using Int.cast_dvd_cast (α := L) _ _ d
  have const (r : ℤ) : aeval s.gen (C r) = (r : L) := aeval_C _ _
  obtain ⟨Q, eq⟩ := X_sub_C_dvd_sub_C_eval (p := s.relation) (a := a)
  have unit : IsUnit (aeval s.gen Q) := by
    apply units
    have test := congrArg (fun P : ℤ[X] => π (aeval s.gen (derivative P))) eq
    simp only [derivative_C, sub_zero, derivative_mul, derivative_X,
      one_mul, map_add, map_mul, map_sub, aeval_X, const, map_intCast,
      digit, sub_self, zero_mul, add_zero] at test
    exact test ▸ s.simple
  have congr : (p : L) ∣ s.gen - a := by
    apply unit.dvd_mul_right.mp
    have test := congrArg (aeval s.gen) eq
    simp only [map_sub, map_mul, aeval_X, const, s.root, zero_sub] at test
    rw [← test, dvd_neg]
    exact value s.relation (by rw [s.root, map_zero])
  intro x hx
  obtain ⟨B, A, nz, clear⟩ := s.clear x
  apply (units _ nz).dvd_mul_left.mp
  rw [clear]
  apply (dvd_sub_left (value A (by rw [← clear, map_mul, hx, mul_zero]))).mp
  obtain ⟨R, hR⟩ := X_sub_C_dvd_sub_C_eval (p := A) (a := a)
  have test := congrArg (aeval s.gen) hR
  simp only [map_sub, map_mul, aeval_X, const] at test
  rw [test]
  exact dvd_mul_of_dvd_left congr _

#print axioms kernel_prime

end LeanProofs.IPRA.Algebra.SimpleResiduePresentation
