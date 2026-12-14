import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTwistDivisibility
import IPRADerivations.Algebra.FiniteSeries.TwistNormFixed

/-! # Separate the twist of the original curve from its correction

The fixed inverse exponential cancels the corresponding power in
the norm. Only the original curve needs a twist factor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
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

def inverseCorrection (p k F R S X d L A : PTm n) :=
  clearedExp p k F R S X d L (jetScale (pw p k) F (wordLength d L) (pred (pw p k)) A) (quo d two)
ipra_subst inverseCorrection [subst_clearedExp,subst_jetScale,subst_wordLength,pw,quo]

theorem twist_source_divisible (p k F R S X d L a h B A e z s W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd : Γ ⊢[PRAAx] le d k) (he : Γ ⊢[PRAAx] le one e)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L))
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) W)
    (step : Γ ⊢[PRAAx] curveAtForm p k F R S X d L a h B ≐
      jetMul (pw p k) F R S (wordLength d L)
        (wordTwist (pw p k) F R S d L z s (curveAtForm p k F R S X d L a h B))
        (wordDilation (pw p k) F d L p W))
    (inv : Γ ⊢[PRAAx] wordTwist (pw p k) F R S d L z s (inverseCorrection p k F R S X d L A) ≐
      inverseCorrection p k F R S X d L A)
    (norm : Γ ⊢[PRAAx] twistNorm (pw p k) F R S d L z s
      (curveAtForm p k F R S X d L a h B) (pred (pw p e)) ≐
        jetPower (pw p k) F R S (wordLength d L) (clearedExp p k F R S X d L A (quo d two)) (pred (pw p e))) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (correctedCurve p k F R S X d L a h B A) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hY : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (curveAtForm p k F R S X d L a h B) :=
    split_curve_support _ _ _ _ _ _ _ _ _ _ (jet_support_act _ _ _ _ _ _ _ _ _ form)
  have hV : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (inverseCorrection p k F R S X d L A) :=
    cleared_exp_support _ _ _ _ _ _ _ _ _ _ (jet_support_scale _ _ _ _ _ _ _ supp)
  refine corrected_curve_divisible p k F R S X d L a h B A e z s W
    hp hk hF hR hd he supp low form ord hW ?_ ?_
  · exact twist_with_fixed_factor _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hY hV step inv
  · exact twist_norm_cancel _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hY hV inv
      (cleared_exp_inverse _ _ _ _ _ _ _ _ _ hp hq hF hR supp low) norm

#print axioms twist_source_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
