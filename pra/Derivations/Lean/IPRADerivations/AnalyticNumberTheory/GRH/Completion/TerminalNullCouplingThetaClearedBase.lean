import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinWeight
import IPRADerivations.Algebra.FiniteSeries.DilationConstants
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScale

/-! The degree-cleared exponential sends zero to one and ignores normalization
of its argument. A scale of one can change a raw table code, but its
powers agree at every order. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

theorem cleared_exp_congr (p k F R S X d L m : PTm n) {A B : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] clearedExp p k F R S X d L A m ≐ clearedExp p k F R S X d L B m := by
  ipra_rw [h] using [subst_clearedExp]

theorem cleared_exp_zero (p k F R S X d L m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] clearedExp p k F R S X d L (jetZero q F N) m ≐ jetUnit q F R S N := by
  intro q N
  refine (cleared_order _ _ _ _ _ _ _ _ _ _ hp hq hF hR (jet_support_zero _ _ _ _ _)
    (jet_vanish_zero _ _ _ _)).eqTrans ?_
  ipra_rw [offset_dilation_zero] using [subst_orderExp]
  exact order_exp_zero _ _ _ _ _ _ _ _ hp hq hF hR

theorem jet_exp_scale_one (p k F R S X d N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] jetExponential p k F R S X d N (jetScale (pw p k) F N one A) m ≐
      jetExponential p k F R S X d N A m := by
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hq,hF,hR] using [subst_jetMainData,subst_jetScale,pw]
  refine (jet_main_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_main_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact jet_piece_congr _ _ _ _ _ _ _ _ (.eqRefl _) (jet_power_scale_one _ _ _ _ _ _ _ hq hF hR)

theorem cleared_exp_scale_one (p k F R S X d L A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] clearedExp p k F R S X d L (jetScale (pw p k) F (wordLength d L) one A) m ≐
      clearedExp p k F R S X d L A m := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_wordLength,subst_jetScale,subst_clearedExp,pw]
  refine (cleared_exp_at _ _ _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine Prf.eqTrans ?_ (cleared_exp_at _ _ _ _ _ _ _ _ _ _ _ hi).eqSymm
  exact entry_congr (jet_exp_scale_one _ _ _ _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)

#print axioms cleared_exp_congr
#print axioms cleared_exp_zero
#print axioms jet_exp_scale_one
#print axioms cleared_exp_scale_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
