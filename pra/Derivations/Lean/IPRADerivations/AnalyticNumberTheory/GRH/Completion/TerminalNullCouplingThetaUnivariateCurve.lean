import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveProgram
import IPRADerivations.Algebra.FiniteSeries.EvaluationArgument

/-! # A common univariate series for the matrix of curve factors

Absorb X in the coefficients before testing the twist. Thus the
test uses the curve at the actual parameter scale even when X
is a nonunit. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitSeries (p k F R S d a h : PTm n) :=
  let q := pw p k
  let C := clearedCurve p k F R S a (coeffZero q F) d
  jetMul q F R S (succ d) (sequence readT (succ d) C) (quadraticSeries p k F R S d h)
ipra_subst splitSeries [pw,subst_clearedCurve,subst_coeffZero,subst_jetMul,subst_sequence,
  subst_quadraticSeries]

def curveSeries (p k F R S X d a h : PTm n) :=
  jetRescale (pw p k) F R S (succ d) X (splitSeries p k F R S d a h)
ipra_subst curveSeries [pw,subst_jetRescale,subst_splitSeries]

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

#print axioms eval_split_series
#print axioms eval_curve_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
