import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-! # Uniqueness for a formal Euler differential equation

In A X f′ = B f the first possible nonzero coefficient at n is
annihilated by n A(0) − B(0). If none of these factors vanish
then the homogeneous equation has only the zero solution. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FormalSeries

open PowerSeries

variable {R : Type*} [CommRing R]

theorem coeff_mul_of_lower_zero (a f : PowerSeries R) (n : ℕ)
    (low : ∀ k, k < n → coeff k f = 0) :
    coeff n (a * f) = constantCoeff a * coeff n f := by
  rw [coeff_mul, Finset.sum_eq_single (0,n)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i,j⟩ h ne
    rw [Finset.mem_antidiagonal] at h
    have hj : j < n := by
      by_contra! hle
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact mul_eq_zero_of_right _ (low j hj)
  · simp

theorem coeff_euler (f : PowerSeries R) (n : ℕ) :
    coeff n (derivative R f * X) = coeff n f * n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := coeff_mul_X_pow (derivative R f) 1 n
    rw [pow_one, coeff_derivative] at h
    simpa only [Nat.cast_succ] using h

theorem euler_eq_zero [IsDomain R] {a b f : PowerSeries R}
    (sep : ∀ n : ℕ, constantCoeff a * n ≠ constantCoeff b)
    (eq : a * (derivative R f * X) = b * f) : f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff n) eq
    have low (k : ℕ) (hk : k < n) : coeff k (derivative R f * X) = 0 := by
      rw [coeff_euler, ih k hk, zero_mul]
    rw [coeff_mul_of_lower_zero _ _ n low, coeff_euler, coeff_mul_of_lower_zero _ _ n ih,
      mul_comm (coeff n f), ← mul_assoc] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left (sep n)

#print axioms euler_eq_zero

end LeanProofs.IPRA.Algebra.FormalSeries
