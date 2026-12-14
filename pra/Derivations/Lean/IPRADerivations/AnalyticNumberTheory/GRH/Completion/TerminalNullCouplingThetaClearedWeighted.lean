import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedPower
import IPRADerivations.Algebra.FiniteSeries.WeightedProduct
import IPRADerivations.Algebra.FiniteSeries.WordOrders

/-! A weighted sum of supported exponents becomes a product at the same precision.
The index bound and all multiplicities are terms of the arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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

def expMatches (f g : PTm 2) (p k F R S X d L H x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    clearedExp (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X)
      (Syn.shift d) (Syn.shift L) (inst2 f (var 0) (Syn.shift x)) (quo (Syn.shift d) two) ≐
    inst2 g (var 0) (Syn.shift y))
ipra_subst expMatches [subst_clearedExp,subst_inst2,quo,Syn.subst_shift,Syn.shift_subst]

theorem cleared_exp_weighted (f g : PTm 2) (p k F R S X d L H W x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] wordOrders f (pw p k) F d L (FiniteSeries.wordBlock d L * two) H x)
    (agree : Γ ⊢[PRAAx] expMatches f g p k F R S X d L H x y) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] clearedExp p k F R S X d L (weightedSum f q F N H W x) (quo d two) ≐
      weightedProduct g q F R S N H W y := by
  dsimp only
  ipra_induct_upto H using [subst_clearedExp,subst_weightedSum,subst_weightedProduct,subst_wordLength,pw,quo]
  · refine (cleared_exp_congr _ _ _ _ _ _ _ _ _ (weighted_sum_zero _ _ _ _ _ _)).eqTrans ?_
    exact (cleared_exp_zero _ _ _ _ _ _ _ _ _ hp hq hF hR).eqTrans (weighted_product_zero _ _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hp,hq,hF,hR,rows] using [subst_prime,subst_wordOrders,subst_wordLength,
      FiniteSeries.subst_wordBlock,subst_clearedExp,subst_weightedSum,subst_weightedProduct,pw,quo]
    ipra_scope i sh Δ shifting [W]
    have pre := word_orders_prefix _ _ _ _ _ _ _ _ W' _ rows (le_of_lt hi)
    have row := word_orders_at _ _ _ _ _ _ _ _ _ rows hi
    refine (cleared_exp_congr _ _ _ _ _ _ _ _ _ (weighted_sum_succ _ _ _ _ _ _ _)).eqTrans ?_
    refine Prf.eqTrans ?_ (weighted_product_succ _ _ _ _ _ _ _ _ _).eqSymm
    refine (cleared_exp_product _ _ _ _ _ _ _ _ _ _ hp hq hF hR pre.andE₁
      (jet_support_scale _ _ _ _ _ _ _ row.andE₁) pre.andE₂
      (jet_vanish_scale _ _ _ _ _ _ row.andE₂)).eqTrans ?_
    refine jet_mul_congr _ _ _ _ _ ih ?_
    refine (cleared_exp_power _ _ _ _ _ _ _ _ _ _ hp hq hF hR row.andE₁ row.andE₂).eqTrans ?_
    exact jet_power_congr _ _ _ _ _ (agree.allOpen.wk2.impE hi) (.eqRefl _)

#print axioms cleared_exp_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
