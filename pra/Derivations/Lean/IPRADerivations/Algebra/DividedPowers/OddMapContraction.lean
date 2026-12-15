import IPRADerivations.Algebra.DividedPowers.OddMapTangent
import IPRADerivations.Algebra.DividedPowers.CubicFrobenius
import IPRADerivations.Algebra.PolynomialFrobeniusFactors

/-! # Removing a Frobenius factor from a cubic map

Contract the numerator, denominator and remaining velocity by p.
The new source parameter is u^p while the target parameter stays a.
All degree bounds, normalization and coprimality pass to this map. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCover

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {p n d r : ℕ}
  {u a : R} {V P D : R[X]}

theorem zero_derivatives (h : OddCover u a V P D n) (two : IsUnit (2 : R))
    (zero : jacobian V P = 0) : derivative V = 0 ∧ derivative P = 0 := by
  have nz : V ≠ 0 := by
    intro eq
    exact h.top.ne_zero (by rw [eq, coeff_zero])
  unfold jacobian at zero
  rw [sub_eq_zero, mul_comm 2 V, mul_assoc] at zero
  obtain ⟨v, q⟩ := zero_derivative_factors h.cop.symm nz zero
  have unit : IsUnit (2 : R[X]) := by simpa only [map_ofNat] using two.map (C : R →+* R[X])
  exact ⟨v, (mul_eq_zero.mp q).resolve_left unit.ne_zero⟩

theorem contraction [CharP R p] (h : OddCover u a V P D n)
    (hp : p.Prime) (half : 2*r+1 = p) (degree : n = d*p+r)
    (two : IsUnit (2 : R)) (good : IsUnit (u^4 - 64)) (zero : jacobian V P = 0) :
    ∃ E : R[X], D = H (C u) X ^ r * expand R p E ∧
      OddCover (u^p) a (contract p V) (contract p P) E d := by
  obtain ⟨dv, dp⟩ := h.zero_derivatives two zero
  have v := expand_contract p dv hp.ne_zero
  have q := expand_contract p dp hp.ne_zero
  have index : (2*d+1)*p = 2*n+1 := by
    rw [add_mul, one_mul, mul_assoc]
    omega
  have hd : (H (C u) X).natDegree = 3 := by
    have four : IsUnit (4 : R) := by rw [show (4 : R) = 2*2 by ring]; exact two.mul two
    exact natDegree_eq_of_le_of_coeff_ne_zero (H_top u).bound
      (by rw [(H_top u).coeff]; exact four.ne_zero)
  have nz : H (C u) X ≠ 0 := fun eq => by simp [eq] at hd
  have diff : derivative (H (C u) X * D^2) = 0 := by
    rw [h.curve]
    simp [oddCubic, derivative_mul, derivative_pow, dv, dp]
  obtain ⟨E, vel⟩ := frobenius_square_factor hp half two nz (H_coprime two good) diff
  refine ⟨E, vel, ?_⟩
  constructor
  · rw [coeff_contract hp.ne_zero, zero_mul, h.p0]
  · rw [coeff_contract hp.ne_zero, zero_mul, h.v0]
  · rw [← isCoprime_expand hp.ne_zero, q, v]
    exact h.cop
  · have le := h.den
    rw [← q, natDegree_expand] at le
    by_contra! lt
    have bad := Nat.mul_le_mul_right p (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at bad
    omega
  · apply Nat.le_of_mul_le_mul_right _ hp.pos
    rw [← natDegree_expand, v, index]
    exact h.num
  · rw [coeff_contract hp.ne_zero, index]
    exact h.top
  · by_cases he : E = 0
    · simp [he]
    have bound := h.vel
    rw [vel, natDegree_mul (pow_ne_zero _ nz) ((expand_ne_zero hp.pos).mpr he),
      natDegree_pow, hd, natDegree_expand] at bound
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    rw [mul_assoc]
    omega
  · apply expand_injective hp.pos
    have src : expand R p (H (C (u^p)) X) = H (C u) X ^ p := by
      rw [H_frobenius hp]
      simp only [H, map_add, map_mul, map_pow, map_ofNat, expand_C, expand_X]
    rw [map_mul, src, map_pow]
    conv_rhs =>
      unfold oddCubic
      simp only [map_add, map_mul, map_pow, map_ofNat, expand_C, v, q]
    have curve := h.curve
    rw [vel] at curve
    have power : H (C u) X ^ p = H (C u) X * (H (C u) X ^ r)^2 := by
      rw [← half, pow_succ _ (2*r), Nat.mul_comm 2 r, pow_mul, mul_comm]
    rw [power]
    unfold oddCubic at curve
    linear_combination curve

#print axioms zero_derivatives
#print axioms contraction

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCover
