import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDivisibleDilation
import IPRADerivations.Algebra.FiniteSeries.TwistRoot

/-! # Recover all degree divisibilities from one twist and a norm

A twist length p^e − 1 is prime to p for positive e. Take the root
inside the finite coefficient algebra before testing the individual
degree layers. The relation and the norm are hypotheses here. -/

set_option autoImplicit false
set_option maxHeartbeats 2260000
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

theorem corrected_curve_divisible (p k F R S X d L a h B A e z s W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd : Γ ⊢[PRAAx] le d k) (he : Γ ⊢[PRAAx] le one e)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L))
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) W)
    (step : Γ ⊢[PRAAx] correctedCurve p k F R S X d L a h B A ≐
      jetMul (pw p k) F R S (wordLength d L)
        (wordTwist (pw p k) F R S d L z s (correctedCurve p k F R S X d L a h B A))
        (wordDilation (pw p k) F d L p W))
    (norm : Γ ⊢[PRAAx] twistNorm (pw p k) F R S d L z s
      (correctedCurve p k F R S X d L a h B A) (pred (pw p e)) ≐
        jetUnit (pw p k) F R S (wordLength d L)) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (correctedCurve p k F R S X d L a h B A) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hm := ModularArithmetic.prime_not_dvd_pred_power p e hp he
  have root := word_twist_root p k F R S d L z s (correctedCurve p k F R S X d L a h B A)
    W (pred (pw p e)) hp hk hF hR hm
    (corrected_curve_support _ _ _ _ _ _ _ _ _ _ _ _ supp form)
    (corrected_curve_unit _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp low)
    (corrected_curve_constant _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp low form ord)
    hW step norm
  ipra_rw [root] using [subst_degreeDivisible]
  exact degree_divisible_dilation _ _ _ _ _ _ hp hd

#print axioms corrected_curve_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
