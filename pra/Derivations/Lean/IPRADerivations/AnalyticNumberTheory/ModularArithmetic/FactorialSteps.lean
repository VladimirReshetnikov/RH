import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialSupport

/-! # Successive prime steps in a cyclic group

The shifts introduced through stage i are killed modulo m by i!.
For a new prime p = i+1 dividing m, the shift m/p is not killed
by i!, but is killed by p!. These tests use only internal terms. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quotient_step_cancel (m p a : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hp : Γ ⊢[PRAAx] le one p) (div : Γ ⊢[PRAAx] dvd p m)
    (killed : Γ ⊢[PRAAx] dvd m (quo m p * a)) : Γ ⊢[PRAAx] dvd p a := by
  have pm := Common.pos_of_one_le hm
  have pp := Common.pos_of_one_le hp
  have split := (eq_of_dvd' pp div).eqTrans (mul_comm _ _)
  have pos : Γ ⊢[PRAAx] quo m p ≐ succ (pred (quo m p)) := by
    ipra_rcases (zero_or_succ (quo m p)) as hz | hs with [pm,split]
    · exact .botE _ (succ_ne_zero' _ (pm.eqSymm.eqTrans (split.eqTrans (mul_eq_zero_of_left hz))))
    · exact hs
  have eq := eq_of_dvd' pm killed
  exact dvd_of_eq' pp (Common.mul_cancel_eq pos
    (eq.eqTrans ((congrMul split (.eqRefl _)).eqTrans (mul_assoc _ _ _))))

theorem prime_step_fresh (m i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hp : Γ ⊢[PRAAx] prime (succ i)) (div : Γ ⊢[PRAAx] dvd (succ i) m) :
    Γ ⊢[PRAAx] neg (dvd m (quo m (succ i) * fact i)) := by
  have unit := Combinatorics.BellTouchard.not_dvd_fact hp i (le_refl _)
  exact .impI (unit.wk.impE (quotient_step_cancel m _ _ hm.wk (Common.one_le_succ i) div.wk .hyp0))

theorem factorial_step_keep (m i x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] dvd m (x * fact i)) :
    Γ ⊢[PRAAx] dvd m (x * fact (succ i)) :=
  dvd_congr ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (fact_succ i zero).eqSymm))
    (dvd_mul' (Common.pos_of_one_le hm) (succ i) hx)

theorem factorial_step_shift (m i x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (div : Γ ⊢[PRAAx] dvd (succ i) m)
    (hx : Γ ⊢[PRAAx] dvd m ((x + quo m (succ i)) * fact i)) :
    Γ ⊢[PRAAx] dvd m (x * fact (succ i)) := by
  have pos := Common.pos_of_one_le hm
  have step : Γ ⊢[PRAAx] dvd m (quo m (succ i) * fact (succ i)) := by
    refine dvd_of_eq' (w := fact i) pos ?_
    refine (congrMul (.eqRefl _) (fact_succ i zero)).eqTrans (Prf.eqTrans ?_
      (congrMul (eq_of_dvd div).eqSymm (.eqRefl _)))
    ipra_ring
  exact dvd_sub' pos (dvd_congr (add_mul _ _ _) (factorial_step_keep _ _ _ hm hx)) step

#print axioms quotient_step_cancel
#print axioms prime_step_fresh
#print axioms factorial_step_keep
#print axioms factorial_step_shift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
