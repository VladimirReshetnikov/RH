import IPRADerivations.Algebra.PolynomialConstantCancellation
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # Dividing a polynomial by a scalar after clearing a power

A factor with invertible constant row stays cancellable modulo every
principal ideal. Over an integrally closed domain, integrality of a
positive power of a quotient suffices for the quotient itself. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

variable {R : Type*} [CommRing R] {W B : R[X]} {z : R}

theorem scalar_dvd_cancel_factor (unit : IsUnit (W.coeff 0)) (h : C z ∣ W * B) :
    C z ∣ B := by
  let I := Ideal.span ({z} : Set R)
  let f := Ideal.Quotient.mk I
  have hz : f z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have prod : W.map f * B.map f = 0 := by
    obtain ⟨A, eq⟩ := h
    rw [← Polynomial.map_mul, eq, Polynomial.map_mul, map_C, hz, map_zero, zero_mul]
  have u : IsUnit ((W.map f).coeff 0) := by rw [coeff_map]; exact unit.map f
  have zero := zero_of_mul_of_unit_constant u prod
  refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => Ideal.mem_span_singleton.mp ?_
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f (B.coeff i) = 0
  rw [← coeff_map, zero, coeff_zero]

theorem scalar_dvd_cancel_power [IsDomain R] [IsIntegrallyClosed R] {n : ℕ}
    (hn : n ≠ 0) (unit : IsUnit (W.coeff 0)) (h : C z ^ n ∣ X * W * B ^ n) :
    C z ∣ B := by
  apply (IsIntegrallyClosed.pow_dvd_pow_iff hn).mp
  rw [← map_pow] at h ⊢
  apply scalar_dvd_cancel_factor unit
  rw [mul_assoc] at h
  refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_
  have row := (C_dvd_iff_dvd_coeff _ _).mp h (i+1)
  rwa [coeff_X_mul] at row

#print axioms scalar_dvd_cancel_factor
#print axioms scalar_dvd_cancel_power

end LeanProofs.IPRA.Algebra
