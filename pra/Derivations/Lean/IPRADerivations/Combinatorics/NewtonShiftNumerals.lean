import IPRADerivations.Combinatorics.NewtonBernoulliValues
import IPRADerivations.Combinatorics.NewtonShiftScale

/-! # Evaluating the Newton shift on fixed degrees

Evaluate the factorial after passing to the quotient. Even at degree
five the multiplier 30240 need never be a unary term. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} (Γ : List (Fm PTm n))

theorem mk_shiftScale (k : ℕ) :
    Q.mk Γ (shiftScale (num k)) = (((k+1)*(k+2).factorial : ℕ) : Q Γ) := by
  change Q.mk Γ (num (k+1) * fact (num (k+2))) = _
  rw [Q.mk_mul,Q.mk_num,mk_factorial,Nat.cast_mul]

theorem mk_shift_one : Q.mk Γ (shiftScale one) = 12 :=
  (mk_shiftScale Γ 1).trans (by norm_num [Nat.factorial])

theorem mk_shift_three : Q.mk Γ (shiftScale (num 3)) = 480 :=
  (mk_shiftScale Γ 3).trans (by norm_num [Nat.factorial])

theorem mk_shift_five : Q.mk Γ (shiftScale (num 5)) = 30240 :=
  (mk_shiftScale Γ 5).trans (by norm_num [Nat.factorial])

#print axioms mk_factorial
#print axioms mk_shiftScale
#print axioms mk_shift_one
#print axioms mk_shift_three
#print axioms mk_shift_five

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
