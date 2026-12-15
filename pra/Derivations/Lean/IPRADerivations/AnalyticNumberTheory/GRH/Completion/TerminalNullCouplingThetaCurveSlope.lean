import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSplitSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.Algebra.FiniteSeries.SlopeMatch
import IPRADerivations.Algebra.FiniteSeries.LinearOrder

/-! # One projected derivative identity for the corrected curve

The slope of the positive factor is explicit. Matching the derivative
of the clearing argument to its projection gives both logarithmic
equations without postulating any logarithmic derivatives. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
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

def curveSlope (p k F R S X d L a h B : PTm n) :=
  splitSlope p k F R S d L a h (jetAct (pw p k) F R S (wordLength d L) X B)
ipra_subst curveSlope [subst_splitSlope,subst_jetAct,pw,subst_wordLength]

def slopeAgreement (p k F R S X d L a h B A m : PTm n) :=
  clearedDerivative p k F R S X d L A ≐
    degreeClass (pw p k) F d L m (succ p) (curveSlope p k F R S X d L a h B)
ipra_subst slopeAgreement [subst_clearedDerivative,subst_degreeClass,pw,subst_curveSlope]

theorem curve_projected_slopes (p k F R S X d L a h B A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one B)
    (eq : Γ ⊢[PRAAx] slopeAgreement p k F R S X d L a h B A m) :
    Γ ⊢[PRAAx] projectedSlopes (pw p k) F R S d L m (succ p)
      (curveAtForm p k F R S X d L a h B) (inverseCorrection p k F R S X d L A)
      (curveSlope p k F R S X d L a h B) := by
  have supported := jet_support_act _ _ _ _ R S _ X _ form
  have linear := word_linear_act_of_homogeneous _ _ R S _ _ X _ (le_trans Common.one_le_two hq) hom
  have deg := word_homogeneous_act _ _ R S _ _ _ X _ hom
  have src := log_euler_split p k F R S _ _ a h _ hp hq hF hR supported linear deg
    (word_linear_vanish _ _ _ _ _ deg)
  have inv := log_euler_inverse p k F R S X _ _ _ hp hq hF hR supp low
  exact .andI (split_slope_support _ _ _ _ _ _ _ _ _ _ supported)
    (.andI (split_slope_unit _ _ _ _ _ _ _ _ _ _ hq hF hR) (.andI src
      (inv.eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_scale_congr _ _ _ (.eqRefl _) eq)))))

#print axioms curve_projected_slopes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
