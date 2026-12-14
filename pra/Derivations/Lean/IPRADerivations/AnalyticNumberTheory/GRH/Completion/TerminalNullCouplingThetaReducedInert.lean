import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertForm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFormHomogeneous
import IPRADerivations.Algebra.FiniteSeries.EvaluationFrobenius
import IPRADerivations.Algebra.FiniteSeries.LinearOrder

/-! # Compute both reduced inert tables before substituting a row -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

def inertSeries (p F R S d C X : PTm n) :=
  let Y := linearFrobeniusSeries p F R S d X two
  jetAct p F R S (succ d) C (jetPower p F R S (succ d) Y (succ p))
ipra_subst inertSeries [subst_linearFrobeniusSeries,subst_jetAct,subst_jetPower]

theorem inert_form_computed (p F R S d L M i C X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    let B := networkForm p F R S d L M i
    let ev := evalJet p F R S d (wordLength d L) B
    Γ ⊢[PRAAx] inertForm p F R S d L M i C X
      (ev (linearFrobeniusSeries p F R S d X two)) (ev (inertSeries p F R S d C X)) := by
  have deg := network_form_homogeneous (Γ := Γ) p F R S d L M i
  have low := word_linear_vanish _ _ _ _ _ deg
  have sol := eval_linear_frobenius p F R S d _ X two _ _ hp hF hR Common.one_le_two low (le_refl _)
  refine .andI sol.andE₁ (.andI sol.andE₂ ?_)
  exact (eval_jet_act _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) (eval_jet_power _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR low (le_refl _)))

#print axioms inert_form_computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
