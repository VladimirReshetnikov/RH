import IPRADerivations.Algebra.PolynomialHomogeneousRows
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! # Coprimality under homogeneous substitution

A reduced fraction remains reduced after substitution into another
reduced fraction if the outer numerator has unit top coefficient.
The denominator may be padded to the numerator degree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial Finset

universe u

theorem coprime_of_field_tests {A : Type u} [CommRing A] {x y : A}
    (test : ∀ {K : Type u} [Field K] (f : A →+* K), f x = 0 → f y ≠ 0) :
    IsCoprime x y := by
  rw [← Ideal.sup_eq_top_iff_isCoprime]
  by_contra h
  obtain ⟨I, inst, le⟩ := Ideal.exists_le_maximal _ h
  letI := Ideal.Quotient.field I
  apply test (Ideal.Quotient.mk I)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_left.trans le) (Ideal.subset_span (Set.mem_singleton x)))
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_right.trans le) (Ideal.subset_span (Set.mem_singleton y)))

variable {R : Type u} [CommRing R] {P V U W : R[X]} {d n : ℕ}

theorem homogeneousSubst_map {A : Type*} [CommRing A] (f : R[X] →+* A)
    (bound : P.natDegree ≤ d) {x : A} (hx : f U = x * f W) :
    f (homogeneousSubst P U W d) = P.eval₂ (f.comp C) x * f W ^ d := by
  rw [homogeneousSubst, map_sum, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le bound), sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have le : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [map_mul, map_pow, hx, mul_pow, RingHom.comp_apply, mul_assoc]
  rw [← pow_add, Nat.add_sub_of_le le]

theorem homogeneousSubst_map_zero {A : Type*} [CommRing A] (f : R[X] →+* A)
    (h : f W = 0) (P U : R[X]) (d : ℕ) :
    f (homogeneousSubst P U W d) = f (C (P.coeff d)) * f U ^ d := by
  rw [homogeneousSubst, map_sum, sum_range_succ]
  have low : ∀ i ∈ range d, f (C (P.coeff i) * U ^ i * W ^ (d-i)) = 0 := by
    intro i hi
    rw [map_mul, map_pow, h, zero_pow (Nat.sub_pos_of_lt (mem_range.mp hi)).ne', mul_zero]
  rw [sum_eq_zero low, zero_add, Nat.sub_self, pow_zero, mul_one, map_mul, map_pow]

theorem homogeneousSubst_coprime (outer : IsCoprime V P) (inner : IsCoprime U W)
    (num : V.natDegree ≤ n) (den : P.natDegree ≤ d) (top : IsUnit (V.coeff n)) :
    IsCoprime (homogeneousSubst V U W n) (homogeneousSubst P U W d * W) := by
  apply coprime_of_field_tests
  intro K inst f hv
  have hw : f W ≠ 0 := by
    intro h
    have hu := (inner.map f).ne_zero_or_ne_zero.resolve_right (not_not.mpr h)
    rw [homogeneousSubst_map_zero f h] at hv
    exact mul_ne_zero ((top.map (f.comp C)).ne_zero) (pow_ne_zero _ hu) hv
  have hu : f U = f U / f W * f W := (div_mul_cancel₀ _ hw).symm
  rw [homogeneousSubst_map f num hu] at hv
  have zero := (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hw)
  have cop := outer.map (eval₂RingHom (f.comp C) (f U / f W))
  rw [map_mul, homogeneousSubst_map f den hu]
  exact mul_ne_zero (mul_ne_zero
    (cop.ne_zero_or_ne_zero.resolve_left (not_not.mpr zero)) (pow_ne_zero _ hw)) hw

#print axioms homogeneousSubst_coprime

end LeanProofs.IPRA.Algebra
