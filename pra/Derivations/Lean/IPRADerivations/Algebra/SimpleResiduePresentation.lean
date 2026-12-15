import IPRADerivations.Algebra.FractionLift
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic

/-! # A single polynomial generator near a residue map

Every element is a fraction of polynomial values with denominator
nonzero at the selected residue. Other roots of the relation may
send the same denominator to zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

variable {L T : Type*} [CommRing L] [CommRing T] {p : ℕ}

structure SimpleResiduePresentation (π : L →+* ZMod p) where
  gen : L
  relation : ℤ[X]
  root : aeval gen relation = 0
  simple : π (aeval gen relation.derivative) ≠ 0
  kernel : ∀ A : ℤ[X], aeval gen A = 0 → relation ∣ A
  clear : ∀ x : L, ∃ B A : ℤ[X], π (aeval gen B) ≠ 0 ∧ aeval gen B * x = aeval gen A

namespace SimpleResiduePresentation

variable {π : L →+* ZMod p} (s : SimpleResiduePresentation π)

theorem residue_eval {a : ℤ} (digit : (a : ZMod p) = π s.gen) (A : ℤ[X]) :
    (↑(A.eval a) : ZMod p) = π (aeval s.gen A) := by
  have eq : aeval (π s.gen) A = π (aeval s.gen A) :=
    aeval_algHom_apply π.toIntAlgHom s.gen A
  rw [← eq, ← digit, aeval_def]
  exact (eval₂_at_apply (algebraMap ℤ (ZMod p)) a).symm

theorem lift {z : T} (root : aeval z s.relation = 0)
    (units : ∀ B : ℤ[X], π (aeval s.gen B) ≠ 0 → IsUnit (aeval z B)) :
    ∃ φ : L →+* T, φ s.gen = z := by
  have kill (A : ℤ[X]) (h : aeval s.gen A = 0) : aeval z A = 0 := by
    obtain ⟨B, hb⟩ := s.kernel A h
    rw [hb, map_mul, root, zero_mul]
  have clear (x : L) : ∃ B A : ℤ[X], IsUnit (aeval z B) ∧ aeval s.gen B * x = aeval s.gen A := by
    obtain ⟨B, A, hb, hx⟩ := s.clear x
    exact ⟨B, A, units B hb, hx⟩
  obtain ⟨φ, image, _⟩ := lift_fractions (R := ℤ[X]) (L := L) (T := T)
    (aeval (R := ℤ) s.gen).toRingHom (aeval (R := ℤ) z).toRingHom kill clear
  refine ⟨φ, ?_⟩
  have eq : φ (aeval s.gen (X : ℤ[X])) = aeval z (X : ℤ[X]) := image X
  rwa [aeval_X, aeval_X] at eq

#print axioms residue_eval
#print axioms lift

end SimpleResiduePresentation
end LeanProofs.IPRA.Algebra
