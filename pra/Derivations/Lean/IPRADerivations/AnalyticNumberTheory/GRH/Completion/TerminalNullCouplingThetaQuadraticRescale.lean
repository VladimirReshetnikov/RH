import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.Algebra.FiniteSeries.RescaleProducts
import IPRADerivations.Algebra.FiniteSeries.MonomialRescale
import IPRADerivations.Algebra.FiniteSeries.JetRescaleAction

/-! # Rescaling a cleared quadratic exponential

Rescaling by z multiplies the parameter by z². Prove the
corresponding statement for arbitrary exponential arguments
before specializing to a quadratic monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

theorem rescale_order_exp (p k F R S X N z A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let D := jetRescale (pw p k) F R S N z
    Γ ⊢[PRAAx] D (orderExp p k F R S X N A m) ≐ orderExp p k F R S X N (D A) m := by
  dsimp only
  refine (offset_rescale_at_zero _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine offset_rescale_sum orderExpBody orderExpBody _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR] using [subst_jetMainData,subst_jetRescale,pw]
  refine (offset_rescale_at_zero _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [order_exp_at,order_exp_at] using [subst_jetRescale]
  unfold jetMainTerm jetPiece
  refine (jet_rescale_scale _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  refine jet_scale_congr _ _ _ (.eqRefl _) ?_
  exact (jet_rescale_act _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_rescale_power _ _ _ _ _ _ _ _ hq hF hR))

theorem quadratic_rescale (p k F R S d z h : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let Q := quadraticSeries p k F R S d
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) z (Q h) ≐
      Q (coeffMul q F R S (coeffPower q F R S z two) h) := by
  refine (rescale_order_exp _ _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact order_exp_congr _ _ _ _ _ _ _ _ (jet_rescale_monomial _ _ _ _ _ _ _ _)

#print axioms rescale_order_exp
#print axioms quadratic_rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
