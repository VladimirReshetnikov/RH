import IPRADerivations.Algebra.FiniteSeries.SumConstant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedExp
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinWeight

/-! # Constant term of the cleared exponential

At address zero the degree used for clearing is zero. Positive
exponential orders vanish at this address, so only the unit remains. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_exp_constant (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (_supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    Γ ⊢[PRAAx] entry (clearedExp p k F R S X d L A (quo d two)) zero ≐
      coeffUnit (pw p k) F R S := by
  have hB := Common.one_le_of_pos (word_block_pos (Γ := Γ) d L)
  have hN : Γ ⊢[PRAAx] lt zero (wordLength d L) := Common.one_le_mul _ _ hB (Common.one_le_succ d)
  refine (cleared_exp_at _ _ _ _ _ _ _ _ _ _ _ hN).eqTrans ?_
  refine jet_sum_constant _ _ _ _ _ _ _ _ hq hF hR hN ?_ ?_
  · refine (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    have deg := (quo_zero (Γ := Γ) (FiniteSeries.wordBlock d L)).eqTrans (add_zero _).eqSymm
    ipra_rw [deg] using [subst_jetMainTerm,subst_entry]
    refine (entry_congr (jet_main_initial _ _ _ _ _ _ _ _ hp hq hF hR) (.eqRefl _)).eqTrans ?_
    exact (sequence_decode constantBody hN).eqTrans (constant_zero _ _ _)
  · ipra_enter [hi,_hm] with [hN,hB,low] using [subst_jetMainData,subst_jetVanish,
      subst_wordLength,FiniteSeries.subst_wordBlock,pw,quo]
    refine (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact jet_main_below _ _ _ _ _ _ _ _ _ _ _ _ low hN
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ hB Common.one_le_two) hi)

#print axioms cleared_exp_constant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
