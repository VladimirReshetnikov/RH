import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.LinearCombination

/-! # Irreducibility of a quartic binomial

A linear factor makes the constant a fourth power. In a product
of two monic quadratics, comparing the odd coefficients forces
the linear terms to vanish or the constant terms to agree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

theorem quartic_binomial_irreducible {K : Type*} [CommRing K] [IsDomain K] {a : K}
    (pos : ¬ IsSquare a) (neg : ¬ IsSquare (-a)) : Irreducible (X ^ 4 - C a) := by
  refine (monic_X_pow_sub_C a (by decide : 4 ≠ 0)).irreducible_iff_natDegree'.mpr ⟨?_, ?_⟩
  · intro eq
    have h := congrArg natDegree eq
    rw [natDegree_X_pow_sub_C, natDegree_one] at h
    contradiction
  intro f g hf hg eq h
  rw [natDegree_X_pow_sub_C, Finset.mem_Ioc] at h
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with dg | dg
  · have root := congrArg (eval (-g.coeff 0)) eq
    have vanish : eval (-g.coeff 0) g = 0 := by
      conv => lhs; arg 2; rw [hg.eq_X_add_C dg]
      simp
    rw [eval_mul, vanish, mul_zero, eval_sub, eval_pow, eval_X, eval_C] at root
    exact pos ⟨(-g.coeff 0)^2, by rw [← sub_eq_zero.mp root.symm]; ring⟩
  have df : f.natDegree = 2 := by
    have h := hf.natDegree_mul hg
    rw [eq, natDegree_X_pow_sub_C, dg] at h
    omega
  have top := hf.nextCoeff_mul hg
  rw [eq] at top
  simp [nextCoeff, df, dg, coeff_X_pow] at top
  have c (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) eq
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  have f2 := df ▸ hf.coeff_natDegree
  have g2 := dg ▸ hg.coeff_natDegree
  simp [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j), Finset.sum_range_succ,
    coeff_X_pow, f2, g2] at c0 c1 c2
  have split : f.coeff 1 * (g.coeff 0 - f.coeff 0) = 0 := by
    linear_combination c1 + f.coeff 0 * top
  rcases mul_eq_zero.mp split with van | same
  · apply pos
    refine ⟨f.coeff 0, ?_⟩
    rw [van, zero_mul, add_zero] at c2
    linear_combination c0 - f.coeff 0 * c2
  · exact neg ⟨f.coeff 0, by rw [sub_eq_zero.mp same] at c0; exact c0.symm⟩

#print axioms quartic_binomial_irreducible

end LeanProofs.IPRA.Algebra
