import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic

/-! # Integer polynomial representatives for a principal residue map

When reduction to ℤ/p has kernel (y), the first N digits give an
integer polynomial in y modulo y^N. Suppose p = y F(y). At any
second solution z of the same equation, agreement at y modulo y^N
implies agreement at z modulo z^N. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.PrincipalResidue

open Polynomial

variable {L T : Type*} [CommRing L] [CommRing T] {p : ℕ} {y : L} {z : T}

theorem digits [NeZero p] (π : L →+* ZMod p) (kernel : ∀ x, π x = 0 → y ∣ x)
    (N : ℕ) (x : L) : ∃ A : ℤ[X], y^N ∣ x - aeval y A := by
  induction N generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    let a := (π x).val
    have h : π (x - a) = 0 := by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨r, hr⟩ := kernel _ h
    obtain ⟨A, hA⟩ := ih r
    refine ⟨X * A + (a : ℤ[X]), ?_⟩
    rw [map_add, map_mul, aeval_X, map_natCast, pow_succ',
      show x - (y * aeval y A + a) = y * (r - aeval y A) by
        rw [← sub_sub, sub_right_comm, hr, mul_sub]]
    exact mul_dvd_mul_left y hA

theorem split_eval (x : T) (A : ℤ[X]) :
    aeval x A = x * aeval x A.divX + (A.coeff 0 : T) := by
  have eq := congrArg (aeval x) (X_mul_divX_add A)
  rw [map_add, map_mul, aeval_X, aeval_C] at eq
  exact eq.symm

private theorem remove_digit (x : T) (F A : ℤ[X]) (h : x * aeval x F = p)
    (b : ℤ) (hb : A.coeff 0 = p*b) :
    aeval x A = x * aeval x (A.divX + F * (b : ℤ[X])) := by
  rw [split_eval x A, hb, Int.cast_mul, Int.cast_natCast, ← h,
    map_add, map_mul, map_intCast, mul_add, mul_assoc]

theorem transfer [IsDomain L] (π : L →+* ZMod p) (zero : π y = 0) (nz : y ≠ 0)
    (F : ℤ[X]) (src : y * aeval y F = p) (dst : z * aeval z F = p)
    (N : ℕ) (A : ℤ[X]) (h : y^N ∣ aeval y A) : z^N ∣ aeval z A := by
  induction N generalizing A with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have vanish : π (aeval y A) = 0 := by
      obtain ⟨w, hw⟩ := h
      rw [hw, map_mul, map_mul, zero, zero_mul, zero_mul]
    rw [split_eval y A, map_add, map_mul, zero, zero_mul, zero_add, map_intCast] at vanish
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp vanish
    rw [remove_digit y F A src b hb, mul_dvd_mul_iff_left nz] at h
    rw [remove_digit z F A dst b hb]
    exact mul_dvd_mul_left z (ih _ h)

#print axioms split_eval
#print axioms digits
#print axioms transfer

end LeanProofs.IPRA.Algebra.PrincipalResidue
