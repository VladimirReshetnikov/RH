import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving
import IPRADerivations.Core.ParityArith

/-! # Odd numbers and their powers, in the two forms used by the libraries

An odd number is given either by its remainder modulo two or by its parity
bit. `par_of_rem_two` passes from the first form to the second, and
`odd_power_succ` writes a power of an odd number as `succ (j + j)` with
`j` its half (`odd_power` gives the remainder of the power). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A number with remainder one modulo two is its doubled half plus one. -/
theorem odd_succ_of_rem (x : PTm n) (odd : Γ ⊢[PRAAx] rem x two ≐ one) :
    Γ ⊢[PRAAx] x ≐ succ (quo x two + quo x two) :=
  ((div_mod_at (x := x) (Common.two_pos (Γ := Γ))).andE₁.eqTrans (congrAdd (.eqRefl _) odd)).eqTrans
    (by ipra_ring)

/-- The parity bit of a number with remainder one modulo two. -/
theorem par_of_rem_two (x : PTm n) (odd : Γ ⊢[PRAAx] rem x two ≐ one) :
    Γ ⊢[PRAAx] par x ≐ one := by
  have e : Γ ⊢[PRAAx] x ≐ one + two * quo x two :=
    (odd_succ_of_rem x odd).eqTrans (by ipra_ring)
  have p1 : Γ ⊢[PRAAx] par (one : PTm n) ≐ one :=
    (par_succ zero).eqTrans ((congrMonus (.eqRefl one) par_zero).eqTrans (monus_zero one))
  exact (congrAp1 parF e).eqTrans ((par_add_two one (quo x two)).eqTrans p1)

/-- A power of an odd number, written as an odd number. -/
theorem odd_power_succ (p k : PTm n) (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    Γ ⊢[PRAAx] pw p k ≐ succ (quo (pw p k) two + quo (pw p k) two) :=
  odd_succ_of_rem (pw p k) (odd_power p k odd)

#print axioms odd_succ_of_rem
#print axioms par_of_rem_two
#print axioms odd_power_succ

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
