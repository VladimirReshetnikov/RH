import IPRADerivations.Algebra.FiniteSeries.ExponentialOrder
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationProduct

/-! # Evaluation of the cleared exponential

The clearing weights and distinguished coefficient stay fixed while
substitution acts on the powers of the argument. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_main_term (p k F R S X u d N Z A i a : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    let E := evalJet (pw p k) F R S d N Z
    Γ ⊢[PRAAx] E (jetMainTerm p k F R S X u (succ d) A i) ≐
      jetMainTerm p k F R S X u N (E A) i := by
  refine (eval_jet_scale _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  refine jet_scale_congr _ _ _ (.eqRefl _) ?_
  exact (eval_jet_act _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) (eval_jet_power _ _ _ _ _ _ _ _ _ _ hq hF hR low cut))

theorem eval_order_exp (p k F R S X d N Z A m a : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    let E := evalJet (pw p k) F R S d N Z
    Γ ⊢[PRAAx] E (orderExp p k F R S X (succ d) A m) ≐
      orderExp p k F R S X N (E A) m := by
  dsimp only
  unfold orderExp
  refine eval_jet_sum _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR,low,cut] using [subst_jetMainData,subst_evalJet,subst_jetVanish,pw]
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (order_exp_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (eval_jet_main_term _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR low cut).eqTrans
    (order_exp_at _ _ _ _ _ _ _ _ _).eqSymm

#print axioms eval_jet_main_term
#print axioms eval_order_exp

end LeanProofs.IPRA.Algebra.FiniteSeries
