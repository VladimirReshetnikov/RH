import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerFixedPoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RootPowerSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPrecision

/-! # Geometric sums at lifted roots

If the period holds modulo q^k, nontriviality modulo q already
forces the geometric sum to vanish modulo q^k. The finite Teichmüller
lift supplies this period from a root modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Algebra.PowerDifference (gd power_diff)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k x w s l : PTm n}

theorem dvd_root_power_sum_at (hq : Γ ⊢[PRAAx] prime q)
    (period : Γ ⊢[PRAAx] rem (pw x l) (pw q k) ≐ rem one (pw q k))
    (ne : Γ ⊢[PRAAx] neg (rem x q ≐ one)) :
    Γ ⊢[PRAAx] dvd (pw q k) (gd one x l) := by
  let S := gd one x l
  have balance : Γ ⊢[PRAAx] x*S + pw one l ≐ S + pw x l :=
    (add_comm _ _).eqTrans ((power_diff one x l).eqTrans
      ((congrAdd (.eqRefl _) (one_mul _)).eqTrans (add_comm _ _)))
  have fix := rem_of_balanced_add (Common.pos_pw (prime_eq_succ_pred hq) k)
    balance (.eqRefl (S + pw x l)) ((rem_of_eq (pw_base_one l)).eqTrans period.eqSymm) (.eqRefl _)
  ipra_cases (zero_or_succ x) as [z,pos] with [hq,ne,fix]
  · exact fix.eqSymm.eqTrans ((rem_of_eq (mul_eq_zero_of_left z)).eqTrans (rem_zero _))
  · exact fixed_multiple hq (Common.one_le_of_pos pos)
      (.impI (ne.wk.impE (Prf.hyp0.eqTrans (Euler.rem_small hq.andE₁.wk hq.andE₁.wk)))) fix

theorem teichmuller_period_of_period (k : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (period : Γ ⊢[PRAAx] rem (pw w l) q ≐ one) :
    Γ ⊢[PRAAx] rem (pw (teichmullerPower q k w) l) (pw q k) ≐ rem one (pw q k) := by
  ipra_cases (zero_or_succ k) as [z,pos] with [hq,period]
  · have e := (congrAp2 powF z (.eqRefl q)).eqTrans (pw_zero q)
    exact (congrAp2 remF (.eqRefl _) e).eqTrans ((Euler.rem_one _).eqTrans
      ((Euler.rem_one _).eqSymm.eqTrans (congrAp2 remF (.eqRefl _) e.eqSymm)))
  have eq := period.eqTrans (Euler.rem_small hq.andE₁ hq.andE₁).eqSymm
  exact (rem_of_eq (teichmuller_power q k w l).eqSymm).eqTrans
    ((teichmuller_congr _ _ _ _ hq.andE₁ (Common.one_le_of_pos pos) eq).eqTrans
      (rem_of_eq (pw_base_one _)))

theorem dvd_teichmuller_root_sum (k : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (period : Γ ⊢[PRAAx] rem (pw w (s*l)) q ≐ one)
    (ne : Γ ⊢[PRAAx] neg (rem (pw w s) q ≐ one)) :
    Γ ⊢[PRAAx] dvd (pw q k) (gd one (pw (teichmullerPower q k w) s) l) := by
  refine dvd_root_power_sum_at hq ((rem_of_eq (pw_pow (teichmullerPower q k w) s l)).eqTrans
    (teichmuller_period_of_period k hq period)) ?_
  have low := (rem_of_eq (teichmuller_power q k w s).eqSymm).eqTrans
    (teichmuller_residue _ _ _ hq)
  exact .impI (ne.wk.impE (low.wk.eqSymm.eqTrans Prf.hyp0))

#print axioms dvd_root_power_sum_at
#print axioms teichmuller_period_of_period
#print axioms dvd_teichmuller_root_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
