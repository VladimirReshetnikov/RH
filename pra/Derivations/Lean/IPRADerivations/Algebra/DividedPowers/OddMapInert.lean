import IPRADerivations.Algebra.DividedPowers.OddMapLinear
import IPRADerivations.Algebra.DividedPowers.OddMapCommutingOrder
import IPRADerivations.Algebra.DividedPowers.OddMapContraction

/-! # A degree-p² map commuting with a non-Frobenius-fixed tangent

The first contraction leaves degree p. Its tangent is row p of
the original numerator. Commutation forces that row to vanish.
A second contraction therefore leaves degree one. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCover

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {p n e r : ℕ} [CharP R p]
  {a : R} {V P D U Q : R[X]}

theorem inert_shape (h : OddCover a a V P D n)
    (hp : p.Prime) (half : 2*r+1 = p) (degree : 2*n+1 = p*p)
    (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64)) (zero : jacobian V P = 0)
    (comm : CommuteCoordinates V P U Q n e) (u0 : U.coeff 0 = 0) (q0 : Q.coeff 0 = 1)
    (different : U.coeff 1 ^ p ≠ U.coeff 1) :
    ∃ b : R, IsUnit b ∧ b^4 = 1 ∧ V = C (b^2) * X^(p*p) ∧ P = 1 ∧
      D = C b * H (C a) X ^ n := by
  have index : n = r*p+r := by
    have eq := congrArg (· * p) half
    change (2*r+1)*p = p*p at eq
    rw [add_mul, one_mul, mul_assoc] at eq
    omega
  obtain ⟨E, ed, first⟩ := h.contraction hp half index two good zero
  obtain ⟨dv, dp⟩ := h.zero_derivatives two zero
  have v := expand_contract p dv hp.ne_zero
  have q := expand_contract p dp hp.ne_zero
  have low : X^p ∣ V := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases eq : i = 0
    · rw [eq, h.v0]
    rw [← v, coeff_expand hp.pos, if_neg (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero eq) hi)]
  have tangent : (contract p V).coeff 1 = 0 := by
    rw [coeff_contract hp.ne_zero, one_mul]
    exact comm.vanish hp.pos (by rw [degree]; exact Nat.le_mul_of_pos_left _ hp.pos)
      low h.p0 u0 q0 different
  letI : Fact p.Prime := ⟨hp⟩
  have good' : IsUnit ((a^p)^4 - 64) := by
    simpa only [map_sub, map_pow, map_ofNat, frobenius_def] using good.map (frobenius R p)
  have zero' := first.zero_jacobian two good tangent
  obtain ⟨F, fe, second⟩ := first.contraction hp half (by simp : r = 0*p+r)
    two good' zero'
  obtain ⟨b, unit, root, num, den, vel⟩ := second.linear two good
  obtain ⟨dv', dp'⟩ := first.zero_derivatives two zero'
  have v' := expand_contract p dv' hp.ne_zero
  have q' := expand_contract p dp' hp.ne_zero
  rw [num, map_mul, expand_C, expand_X] at v'
  rw [den, map_one] at q'
  rw [← v', map_mul, expand_C, map_pow (expand R p), expand_X, ← pow_mul X] at v
  rw [← q', map_one] at q
  refine ⟨b, unit, root, v.symm, q.symm, ?_⟩
  have src : expand R p (H (C (a^p)) X) = H (C a) X ^ p := by
    rw [H_frobenius hp]
    simp only [H, map_add, map_mul, map_pow, map_ofNat, expand_C, expand_X]
  rw [ed, fe, vel, expand_C, map_mul, map_pow (expand R p), src, expand_C, index, pow_add,
    Nat.mul_comm r p, pow_mul]
  ring

#print axioms inert_shape

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCover
