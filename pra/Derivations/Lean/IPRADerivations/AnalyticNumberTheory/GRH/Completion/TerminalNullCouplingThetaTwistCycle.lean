import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.Algebra.FiniteSeries.TwistNormRoot

/-! # Divisibility from the original curve and a cyclic power identity

The correction is fixed because it is the normalized prime-to-p
root of a cyclic norm. Its inverse is fixed as well. -/

set_option autoImplicit false
set_option maxHeartbeats 2470000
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

theorem curve_cycle_divisible (p k F R S X d L a h B A e z s W : PTm n)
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
    (cycle : Γ ⊢[PRAAx] twistOrbit (pw p k) F R S d L z s
      (curveAtForm p k F R S X d L a h B) (pred (pw p e)) ≐ curveAtForm p k F R S X d L a h B)
    (norm : Γ ⊢[PRAAx] twistNorm (pw p k) F R S d L z s
      (curveAtForm p k F R S X d L a h B) (pred (pw p e)) ≐
        jetPower (pw p k) F R S (wordLength d L) (clearedExp p k F R S X d L A (quo d two)) (pred (pw p e))) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (correctedCurve p k F R S X d L a h B A) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hm := ModularArithmetic.prime_not_dvd_pred_power p e hp he
  have mask := jet_support_scale _ _ _ _ _ (pred (pw p k)) _ supp
  have van := jet_vanish_scale _ _ _ (pred (pw p k)) _ _ low
  refine twist_source_divisible p k F R S X d L a h B A e z s W
    hp hk hF hR hd he supp low form ord hW step ?_ norm
  refine twist_fixed_inverse (pw p k) F R S d L z s (clearedExp p k F R S X d L A (quo d two))
    (inverseCorrection p k F R S X d L A) hq hF hR
    (cleared_exp_support _ _ _ _ _ _ _ _ _ _ supp) (cleared_exp_support _ _ _ _ _ _ _ _ _ _ mask)
    (cleared_exp_unit _ _ _ _ _ _ _ _ _ hp hq hF hR mask van) ?_
    (cleared_exp_inverse _ _ _ _ _ _ _ _ _ hp hq hF hR supp low)
  exact twist_norm_root _ _ _ _ _ _ _ _ _ _ _ _ hp hk hF hR hm
    (cleared_exp_support _ _ _ _ _ _ _ _ _ _ supp)
    (cleared_exp_unit _ _ _ _ _ _ _ _ _ hp hq hF hR supp low)
    (cleared_exp_constant _ _ _ _ _ _ _ _ _ hp hq hF hR supp low)
    (split_curve_support _ _ _ _ _ _ _ _ _ _ (jet_support_act _ _ _ _ _ _ _ _ _ form)) cycle norm

#print axioms curve_cycle_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
