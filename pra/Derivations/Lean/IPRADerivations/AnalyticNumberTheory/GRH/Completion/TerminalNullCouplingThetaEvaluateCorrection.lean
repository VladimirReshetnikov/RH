import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.Algebra.FiniteSeries.EvaluationDivisibility
import IPRADerivations.Algebra.FiniteSeries.MatrixTaylorOrder

/-! # One univariate test for the corrected curve on every matrix row

The exponential uses the shifted power p^(i-2) on coefficient i.
Substitution carries this to the same weight by total degree. -/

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

def correctedSeries (f : PTm 2) (p k F R S X d Y x : PTm n) :=
  let q := pw p k
  let A := jetScale q F (succ d) (pred q) (sequence f (succ d) x)
  let B := jetWeights (pw (fstT (var 1)) (monus (var 0) (sndT (var 1)))) q F (succ d) (pairT p two) A
  jetMul q F R S (succ d) Y (orderExp p k F R S X (succ d) B (quo d two))
ipra_subst correctedSeries [subst_jetMul,subst_orderExp,subst_jetWeights,subst_jetScale,
  subst_sequence,pw,quo]

theorem eval_corrected_series (f : PTm 2) (p k F R S X d L Y x Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one Z)
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p k) F x) :
    let q := pw p k
    let N := wordLength d L
    let E := evalJet q F R S d N Z
    let A := taylorAt f q F R S N (succ d) Z x
    Γ ⊢[PRAAx] E (correctedSeries f p k F R S X d Y x) ≐
      removeExponential p k F R S X d L (E Y) A := by
  intro q N E A
  have pos := le_trans Common.one_le_two hq
  have ord := word_linear_vanish _ _ _ _ _ hom
  have mask := taylor_at_support wordMask f (pairT d L) q F R S N (succ d) Z x
    (word_mask_zero _ _) (word_support_closed _ _) supp
  have vanish := taylor_at_vanish f q F R S N (succ d) Z x _ _ ord low
  have clear := cleared_order p k F R S X d L (jetScale q F N (pred q) A) (quo d two) hp hq hF hR
    (jet_support_scale _ _ _ _ _ _ _ mask) (jet_vanish_scale _ _ _ _ _ _ vanish)
  refine (eval_jet_mul _ _ _ _ _ _ _ _ _ _ hq hF hR ord (le_refl _)).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (eval_order_exp _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ord (le_refl _)).eqTrans
    (Prf.eqTrans ?_ clear.eqSymm)
  refine order_exp_congr _ _ _ _ _ _ _ _ ?_
  refine (degree_weights_eval _ _ _ _ _ _ _ _ _ _ pos supp hom).eqSymm.eqTrans ?_
  refine degree_weights_congr _ _ _ _ _ _ ?_
  exact (eval_jet_scale _ _ _ _ _ _ _ _ _ pos).eqTrans
    (jet_scale_congr _ _ _ (.eqRefl _) (eval_jet_sequence _ _ _ _ _ _ _ _ _))

#print axioms eval_corrected_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
