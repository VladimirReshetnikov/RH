import IPRADerivations.Algebra.DividedPowers.OddMapTangent
import Mathlib.Algebra.CharP.Frobenius

/-! # The sign of a Frobenius multiplier

Evaluate the curve equation at one. When the squared parameter is
nonzero and fixed by the given Frobenius power, this forces a fourth
root of unity to be a sign. For a monic numerator the leading
coefficient gives the sign test even at parameter zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCover

open Polynomial

variable {R : Type*} [CommRing R] {p ν r ℓ : ℕ} [CharP R p]
  {a b : R} {V P D : R[X]}

theorem parameter_relation (h : OddCover a a V P D r)
    (hp : p.Prime) (degree : 2*r+1 = ν) (power : ν = p^ℓ)
    (root : b^4 = 1) (num : V = C (b^2) * X^ν) (den : P = 1)
    (vel : D = C b * H (C a) X ^ r) :
    b^2 * (a^2)^ν = a^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have curve := h.curve
  rw [num, den, vel] at curve
  have eq := congrArg (Polynomial.eval 1) curve
  have row : H a 1 * (b * H a 1 ^ r)^2 = oddCubic a (b^2) 1 := by
    simpa only [H, oddCubic, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_one, eval_ofNat, one_pow, mul_one] using eq
  have lhs : H a 1 * (b * H a 1 ^ r)^2 = b^2 * H a 1 ^ ν := by
    rw [← degree, pow_succ (H a 1) (2*r), Nat.mul_comm 2 r, pow_mul]
    ring
  have fr : H a 1 ^ ν = 4 + 4 + (a^2)^ν := by
    rw [power]
    change iterateFrobenius R p ℓ (H a 1) = 4 + 4 + iterateFrobenius R p ℓ (a^2)
    simp only [H, map_add, map_ofNat, one_pow, mul_one]
  have rhs : oddCubic a (b^2) 1 = b^2 * (4+4) + a^2 := by
    unfold oddCubic
    rw [pow_succ (b^2) 2, ← pow_mul, show 2*2 = (4 : ℕ) by decide, root]
    ring
  rw [lhs, fr, rhs, mul_add] at row
  exact add_left_cancel row

theorem sign_of_square [IsDomain R] (hp : p.Prime) (one : b^2 = 1) :
    ∃ j : ℕ, (j = 1 ∨ j = p-1) ∧ (j : R) = b := by
  rcases sq_eq_one_iff.mp one with pos | neg
  · exact ⟨1, Or.inl rfl, by rw [Nat.cast_one, pos]⟩
  · exact ⟨p-1, Or.inr rfl, by rw [Nat.cast_sub hp.pos, Nat.cast_one,
      CharP.cast_eq_zero R p, zero_sub, neg]⟩

theorem sign_of_top [IsDomain R] (hp : p.Prime) (top : V.coeff ν = 1)
    (num : V = C (b^2) * X^ν) :
    ∃ j : ℕ, (j = 1 ∨ j = p-1) ∧ (j : R) = b := by
  apply sign_of_square hp
  rwa [num, coeff_C_mul_X_pow, if_pos rfl] at top

theorem sign_numeral [IsDomain R] (h : OddCover a a V P D r)
    (hp : p.Prime) (degree : 2*r+1 = ν) (power : ν = p^ℓ)
    (root : b^4 = 1) (num : V = C (b^2) * X^ν) (den : P = 1)
    (vel : D = C b * H (C a) X ^ r)
    (nz : a ≠ 0) (fixed : (a^2)^ν = a^2) :
    ∃ j : ℕ, (j = 1 ∨ j = p-1) ∧ (j : R) = b := by
  have eq := h.parameter_relation hp degree power root num den vel
  rw [fixed] at eq
  have one : b^2 = 1 := mul_right_cancel₀ (pow_ne_zero 2 nz) (eq.trans (one_mul _).symm)
  exact sign_of_square hp one

#print axioms parameter_relation
#print axioms sign_of_top
#print axioms sign_numeral

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCover
