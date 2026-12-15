import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-! # The first two rows of a homogeneous substitution

These low coefficients do not require division or a domain assumption.
The degree parameter permits zero padding. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial Finset

variable {R : Type*} [CommRing R] {V W : R[X]}

noncomputable def homogeneousSubst (P V W : R[X]) (d : ℕ) : R[X] :=
  ∑ i ∈ range (d+1), C (P.coeff i) * V^i * W^(d-i)

theorem pow_coeff_zero (V : R[X]) (n : ℕ) : (V^n).coeff 0 = V.coeff 0 ^ n :=
  map_pow constantCoeff V n

theorem pow_coeff_one_of_normalized (w : W.coeff 0 = 1) (n : ℕ) :
    (W^n).coeff 1 = (n : R) * W.coeff 1 := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_coeff_one, pow_coeff_zero, w, ih, one_pow, Nat.cast_succ]
    ring

theorem homogeneousSubst_zero (P : R[X]) (d : ℕ) (v : V.coeff 0 = 0) (w : W.coeff 0 = 1) :
    (homogeneousSubst P V W d).coeff 0 = P.coeff 0 := by
  unfold homogeneousSubst
  rw [finsetSum_coeff, sum_range_succ']
  simp [mul_coeff_zero, pow_coeff_zero, v, w]

theorem homogeneousSubst_one {P : R[X]} {d : ℕ} (bound : P.natDegree ≤ d)
    (v : V.coeff 0 = 0) (w : W.coeff 0 = 1) :
    (homogeneousSubst P V W d).coeff 1 =
      P.coeff 0 * (d : R) * W.coeff 1 + P.coeff 1 * V.coeff 1 := by
  unfold homogeneousSubst
  rw [finsetSum_coeff, sum_range_succ']
  cases d with
  | zero =>
    have low := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt bound (by decide : 0 < 1))
    simp [low]
  | succ d =>
    rw [sum_range_succ']
    have skip (i : ℕ) : (V^(i+1+1)).coeff 1 = 0 := by
      rw [pow_succ, mul_coeff_one, pow_coeff_zero, v]
      simp
    simp [mul_coeff_one, mul_coeff_zero, skip, pow_coeff_zero,
      pow_coeff_one_of_normalized w, v, w]
    ring

#print axioms homogeneousSubst_zero
#print axioms homogeneousSubst_one

end LeanProofs.IPRA.Algebra
