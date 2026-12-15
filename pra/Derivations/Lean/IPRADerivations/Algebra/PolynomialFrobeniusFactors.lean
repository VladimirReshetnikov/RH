import IPRADerivations.Algebra.PolynomialHalfDifferential
import Mathlib.Algebra.Polynomial.Expand

/-! # Factoring out the first Frobenius in polynomial identities

A reduced rational coordinate with zero derivative has both rows
supported on multiples of p. For a product W D² with zero derivative,
separate W^((p−1)/2) from D before contracting the remaining rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {V P W D B : R[X]}

theorem zero_derivative_factors (cop : IsCoprime V P) (nz : V ≠ 0)
    (diff : derivative V * P = V * B) : derivative V = 0 ∧ B = 0 := by
  have dvd : V ∣ derivative V * P := ⟨B, diff⟩
  have zero := dvd_derivative_iff.mp (cop.dvd_of_dvd_mul_right dvd)
  rw [zero, zero_mul] at diff
  exact ⟨zero, (mul_eq_zero.mp diff.symm).resolve_left nz⟩

theorem frobenius_square_factor {p d : ℕ} [CharP R p] (hp : p.Prime) (degree : 2*d+1 = p)
    (two : IsUnit (2 : R)) (nz : W ≠ 0) (cop : IsCoprime W (derivative W))
    (zero : derivative (W * D^2) = 0) :
    ∃ E : R[X], D = W^d * expand R p E := by
  by_cases hd : D = 0
  · exact ⟨0, by rw [hd, map_zero, mul_zero]⟩
  have diff : 2 * W * derivative D + derivative W * D = 0 := by
    apply mul_left_cancel₀ hd
    rw [derivative_mul, derivative_sq, map_ofNat] at zero
    linear_combination zero
  have units (j : ℕ) (hj : j < d) : IsUnit (2 * (j : R) + 1) := by
    have u : IsUnit ((2*j+1 : ℕ) : R) :=
      (CharP.isUnit_natCast_iff hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simpa using u
  obtain ⟨E, eq⟩ := half_differential_dvd (IsRegular.of_ne_zero nz).left cop units diff
  have prod : W * D^2 = W^p * E^2 := by
    rw [eq, ← degree, pow_succ W (2*d), Nat.mul_comm 2 d, pow_mul]
    ring
  have wp : derivative (W^p) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero (R := R) p, map_zero, zero_mul, zero_mul]
  have he : E ≠ 0 := fun h => hd (by rw [eq, h, mul_zero])
  have t : (2 : R[X]) ≠ 0 := by simpa only [map_ofNat] using (two.map (C : R →+* R[X])).ne_zero
  rw [prod, derivative_mul, wp, zero_mul, zero_add, derivative_sq, map_ofNat] at zero
  have de : derivative E = 0 := by simpa [nz, he, t] using zero
  exact ⟨contract p E, by rw [expand_contract p de hp.ne_zero, ← eq]⟩

#print axioms zero_derivative_factors
#print axioms frobenius_square_factor

end LeanProofs.IPRA.Algebra
