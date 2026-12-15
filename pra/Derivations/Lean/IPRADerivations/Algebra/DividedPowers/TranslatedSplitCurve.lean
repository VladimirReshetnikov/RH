import IPRADerivations.Algebra.DividedPowers.TranslatedTaylor
import IPRADerivations.Algebra.DividedPowers.TranslatedSeries
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeriesEvaluation
import IPRADerivations.Algebra.FiniteSeries.EvaluationArgument
import IPRADerivations.Algebra.FiniteSeries.ClearedExponentialPowers

/-! # Split off a quadratic term and evaluate the translated curve at a linear form -/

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

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def splitCurve (p k F R S d L a h Z : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  let T := thetaTaylor p k F R S d L a (coeffZero q F) Z
  let Q := quadraticTerm q F R S N h Z
  jetMul q F R S N T (clearedExp p k F R S (coeffUnit q F R S) d L Q (quo d two))
omit [Coefficients] in
ipra_subst splitCurve [subst_jetMul,subst_thetaTaylor,subst_quadraticTerm,subst_clearedExp,
  subst_wordLength,subst_coeffZero,subst_coeffUnit,pw,quo]

theorem split_curve_support (p k F R S d L a h Z : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (splitCurve p k F R S d L a h Z) := by
  refine jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) ?_ ?_
  · exact taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp
  · exact cleared_exp_support _ _ _ _ _ _ _ _ _ _ (quadratic_support _ _ _ _ _ _ _ _ supp)

theorem split_curve_unit [ModularCoefficients] (p k F R S d L a h Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) Z (FiniteSeries.wordBlock d L)) :
    let q := pw p k
    let N := wordLength d L
    let Y := splitCurve p k F R S d L a h Z
    Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y := by
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_)
  exact cleared_exp_unit _ _ _ _ _ _ _ _ _ hp hq hF hR (quadratic_support _ _ _ _ _ _ _ _ supp)
    (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ low))

def curveAtForm (p k F R S X d L a h B : PTm n) :=
  splitCurve p k F R S d L a h (jetAct (pw p k) F R S (wordLength d L) X B)
omit [Coefficients] in
ipra_subst curveAtForm [subst_splitCurve,subst_jetAct,subst_wordLength,pw]

variable [ModularCoefficients]

theorem eval_split_series (p k F R S d L a h Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one Z) :
    Γ ⊢[PRAAx] evalJet (pw p k) F R S d (wordLength d L) Z (splitSeries p k F R S d a h) ≐
      splitCurve p k F R S d L a h Z := by
  have low := word_linear_vanish _ _ _ _ _ hom
  refine (eval_jet_mul _ _ _ _ _ _ _ _ _ _ hq hF hR low (le_refl _)).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (eval_jet_sequence readT _ _ _ _ _ _ _ _)
    (eval_quadratic_series _ _ _ _ _ _ _ _ _ hp hq hF hR supp hom)

theorem eval_curve_series (p k F R S X d L a h B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one B) :
    Γ ⊢[PRAAx] evalJet (pw p k) F R S d (wordLength d L) B (curveSeries p k F R S X d a h) ≐
      curveAtForm p k F R S X d L a h B := by
  refine (eval_jet_rescale _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact eval_split_series _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (jet_support_act _ _ _ _ _ _ _ _ _ supp) (word_homogeneous_act _ _ _ _ _ _ _ _ _ hom)

#print axioms split_curve_support
#print axioms split_curve_unit
#print axioms eval_split_series
#print axioms eval_curve_series

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
