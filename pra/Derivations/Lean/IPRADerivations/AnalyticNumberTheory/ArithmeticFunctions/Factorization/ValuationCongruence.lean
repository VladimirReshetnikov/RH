import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-!
# The exact precision needed to transfer a nonzero prime valuation

For a positive natural x compare remainders modulo p^(v_p(x)+1).
The first v_p(x) powers divide both inputs. The next power fails to
divide both, so the second input is positive and has the same valuation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ValuationCongruence

open_ipra
open Valuation (val pw_pos' val_dvd val_not_dvd)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (p x : PTm n) : PTm n := pw p (succ (val p x))
ipra_subst cutoff [Valuation.subst_val]

theorem cutoff_positive (p x : PTm n) (h₂ : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] cutoff p x ≐ succ (pred (cutoff p x)) :=
  pw_pos' (Common.pos_of_two_le h₂) _

theorem valuation_from_remainder (p x y : PTm n)
    (h₂ : Γ ⊢[PRAAx] le two p) (hx : Γ ⊢[PRAAx] x ≐ succ (pred x))
    (h : Γ ⊢[PRAAx] rem y (cutoff p x) ≐ rem x (cutoff p x)) :
    Γ ⊢[PRAAx] (y ≐ succ (pred y)) ⋏ (val p y ≐ val p x) := by
  let d := pw p (val p x)
  let M := cutoff p x
  have hm : Γ ⊢[PRAAx] M ≐ succ (pred M) := cutoff_positive p x h₂
  have hd : Γ ⊢[PRAAx] d ≐ succ (pred d) := pw_pos' (Common.pos_of_two_le h₂) _
  have fac : Γ ⊢[PRAAx] M ≐ d*p := pw_succ _ _
  have r : Γ ⊢[PRAAx] rem y d ≐ rem x d :=
    (Division.rem_rem_of_mul (x := y) hd hm fac).eqSymm.eqTrans
      ((congrAp2 remF h (.eqRefl d)).eqTrans (Division.rem_rem_of_mul (x := x) hd hm fac))
  have hy : Γ ⊢[PRAAx] neg (dvd M y) :=
    .impI (.impE (val_not_dvd h₂ hx).wk (h.wk.eqSymm.eqTrans Prf.hyp0))
  exact Valuation.exact_of_dvd_not_dvd h₂ (r.eqTrans (val_dvd (p := p) (m := x))) hy

theorem valuation_from_remainder_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (le two (var 0) ⟶ var 1 ≐ succ (pred (var 1)) ⟶
      rem (var 2) (cutoff (var 0) (var 1)) ≐ rem (var 1) (cutoff (var 0) (var 1)) ⟶
      (var 2 ≐ succ (pred (var 2))) ⋏ (val (var 0) (var 2) ≐ val (var 0) (var 1))) :=
  closeUniv 3 (.impI (.impI (.impI (valuation_from_remainder _ _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.ValuationCongruence
