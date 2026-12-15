import IPRADerivations.Algebra.DividedPowers.TranslatedCurveUnits
import IPRADerivations.Algebra.FiniteSeries.DivisibleDilation
import IPRADerivations.Algebra.FiniteSeries.TwistRoot
import IPRADerivations.Algebra.FiniteSeries.TwistNormFixed

/-! # Obtain degree divisibility from a twist of a translated curve

The inverse exponential is fixed by the twist. Its power cancels
against the norm of the original curve. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem corrected_curve_support (p k F R S X d L a h B A : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (correctedCurve p k F R S X d L a h B A) :=
  jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _)
    (split_curve_support _ _ _ _ _ _ _ _ _ _ (jet_support_act _ _ _ _ _ _ _ _ _ form))
    (cleared_exp_support _ _ _ _ _ _ _ _ _ _ (jet_support_scale _ _ _ _ _ _ _ supp))

variable [ModularCoefficients]

theorem corrected_curve_unit (p k F R S X d L a h B A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let Y := correctedCurve p k F R S X d L a h B A
    Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y := by
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_)
  exact cleared_exp_unit _ _ _ _ _ _ _ _ _ hp hq hF hR
    (jet_support_scale _ _ _ _ _ _ _ supp) (jet_vanish_scale _ _ _ _ _ _ low)

variable [CoordinateCoefficients]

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

#print axioms corrected_curve_support
#print axioms corrected_curve_unit
#print axioms corrected_curve_divisible
#print axioms twist_source_divisible

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
