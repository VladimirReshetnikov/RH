import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaOrderDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinWeight
import IPRADerivations.Algebra.FiniteSeries.EulerSums
import IPRADerivations.Algebra.FiniteSeries.LogEuler

/-! # Logarithmic derivative of a finite exponential

Clear twice the order of each summand. The Euler recurrence
uses the same finite sum on both sides because the last term
times the differentiated argument vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem euler_order_steps (p k F R S X d L A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A) :
    let N := wordLength d L
    let x := jetMainData p k F R S X zero N A
    Γ ⊢[PRAAx] eulerSteps orderExpBody orderExpBody (pw p k) F R S d L x x
      (orderDerivative p k F R S X d L A) m := by
  dsimp only
  unfold eulerSteps
  ipra_enter [_hi] with [hp,hq,hF,hR,supp] using [subst_prime,subst_wordLength,subst_jetSupport,
    subst_jetMainData,subst_orderDerivative,pw]
  refine (word_euler_congr _ _ _ _ (order_exp_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (euler_main_step _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp).eqTrans
    (jet_mul_congr _ _ _ _ _ (order_exp_at _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _))

theorem log_euler_order_exp (p k F R S X d L A a m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A a)
    (cut : Γ ⊢[PRAAx] le (wordLength d L) (a * succ m)) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] logEuler q F R S d L (orderExp p k F R S X N A m)
      (orderDerivative p k F R S X d L A) := by
  have pos := le_trans Common.one_le_two hq
  refine word_euler_sum _ _ _ _ _ _ _ _ _ _ _ _ pos ?_
    (euler_order_steps _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp) ?_
  · refine (word_euler_congr _ _ _ _ ((order_exp_at _ _ _ _ _ _ _ _ _).eqTrans
      (jet_main_initial _ _ _ _ _ _ _ _ hp hq hF hR))).eqTrans ?_
    exact word_euler_unit _ _ _ _ _ _ pos
  · refine (jet_mul_congr _ _ _ _ _ (order_exp_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine jet_vanish_zero_mul _ _ _ _ _ _ _ _ _ ?_ ?_ (le_congr (.eqRefl _) (mul_succ _ _) cut)
    · exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _
        (jet_vanish_power _ _ _ _ _ _ _ _ low))
    · exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _
        (word_euler_vanish _ _ _ _ _ _ low))

#print axioms euler_order_steps
#print axioms log_euler_order_exp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
