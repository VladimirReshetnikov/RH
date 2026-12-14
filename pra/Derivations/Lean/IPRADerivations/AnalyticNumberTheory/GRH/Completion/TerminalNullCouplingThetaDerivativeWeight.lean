import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorialWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightProduct

/-! Formal differentiation for factorial weights at a fixed modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients (coeffScale)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden bden_pos quo_of_eq)
open Primes (prime)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem derivative_weight_zero (p k F A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] coeffScale (pw p k) F (weight p k (zero+zero) zero) A ≐
      coeffScale (pw p k) F one A := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine scalar_residue_congr _ _ _ _ _ pos ?_
  have eq := weight_factorial p k zero hp
  have f : Γ ⊢[PRAAx] fact zero ≐ one := fact_zero zero
  have prod := (congrMul (.eqRefl (weight p k (zero+zero) zero)) f).eqTrans (Common.mul_one_right _)
  exact (congrAp2 remF prod.eqSymm (.eqRefl _)).eqTrans
    (eq.eqTrans (congrAp2 remF (pw_zero _) (.eqRefl _)))

theorem derivative_weight_step (p k F i A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (succ i) (coeffScale q F (weight p k (succ i+succ i) (succ i)) A) ≐
      coeffScale q F p (coeffScale q F (weight p k (i+i) i) A) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have f : Γ ⊢[PRAAx] fact one ≐ one :=
    (fact_succ zero zero).eqTrans ((Common.mul_one_right _).eqTrans (fact_zero zero))
  have add : Γ ⊢[PRAAx] one+i ≐ succ i :=
    (add_comm _ _).eqTrans (succ_eq_add_one i).eqSymm
  have b : Γ ⊢[PRAAx] binom (one+i) one ≐ succ i := by
    refine quo_of_eq (bden_pos _ _) ?_
    have d := (congrMonus add (.eqRefl one)).eqTrans ((succ_monus_succ i zero).eqTrans (monus_zero i))
    have eq := (congrMul f (congrAp2 factF d (.eqRefl zero))).eqTrans (one_mul _)
    exact (congrAp2 factF add (.eqRefl zero)).eqTrans
      ((fact_succ i zero).eqTrans (congrMul eq.eqSymm (.eqRefl _)))
  have prod := (congrMul (.eqRefl (weight p k (one+one) one)) f).eqTrans (Common.mul_one_right _)
  have small := (congrAp2 remF prod.eqSymm (.eqRefl (pw p k))).eqTrans
    ((weight_factorial p k one hp).eqTrans (congrAp2 remF (pw_one _) (.eqRefl _)))
  have split := weight_product p k one i hp
  ipra_rw [b,add] at split using [subst_weight,rem]
  refine scalar_product_congr _ _ _ _ _ _ _ pos ?_
  refine (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans (split.eqTrans ?_)
  exact rem_mul_congr (Common.pos_of_one_le pos) small (.eqRefl _)

#print axioms derivative_weight_zero
#print axioms derivative_weight_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
