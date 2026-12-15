import Mathlib.Algebra.Polynomial.Taylor
import IPRADerivations.Algebra.PrincipalResidueDigits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Reduce simple root lifting to a polynomial contraction

At a root a modulo p take any inverse j of the derivative modulo p.
Writing the lift as a + pt gives a fixed point equation t = c + pH(t)
over the integers. Its solutions give roots in any ring where j is
a unit, even if p is a zero divisor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

variable {R : Type*} [CommRing R]

open PrincipalResidue (split_eval)

theorem integral_taylor_two (P : ℤ[X]) (a : ℤ) (x : R) :
    aeval (a + x) P = ↑(P.eval a) + x * ↑(P.derivative.eval a) +
      x^2 * aeval x (taylor a P).divX.divX := by
  have eq : aeval (a + x) P = aeval x (taylor a P) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, add_comm]
    rfl
  rw [eq, split_eval x (taylor a P), split_eval x (taylor a P).divX,
    coeff_divX, taylor_coeff_zero, taylor_coeff_one]
  ring

noncomputable def henselTail (P : ℤ[X]) (a d : ℤ) (p j : ℕ) : ℤ[X] :=
  -C d * X - C (j : ℤ) * X^2 * (taylor a P).divX.divX.comp (C (p : ℤ) * X)

theorem root_of_contraction (P : ℤ[X]) (a b d : ℤ) (p j : ℕ)
    (root : P.eval a = p*b) (inv : (j : ℤ) * P.derivative.eval a = 1 + p*d)
    (unit : IsUnit (j : R)) (t : R)
    (fixed : t = ↑(-(j : ℤ)*b) + p * aeval t (henselTail P a d p j)) :
    aeval ((a : R) + p*t) P = 0 := by
  have inv' := congrArg (fun z : ℤ => (z : R)) inv
  simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] at inv'
  simp only [henselTail, aeval_comp, map_sub, map_mul, map_pow, map_neg, aeval_X,
    aeval_C, Int.cast_mul, Int.cast_neg, Int.cast_natCast, map_natCast, show ∀ x : ℤ, algebraMap ℤ R x = ↑x from fun _ => rfl] at fixed
  apply unit.mul_right_cancel
  rw [integral_taylor_two, root, Int.cast_mul, Int.cast_natCast, zero_mul]
  linear_combination (p : R) * fixed + (p : R) * t * inv'

#print axioms integral_taylor_two
#print axioms root_of_contraction

end LeanProofs.IPRA.Algebra
