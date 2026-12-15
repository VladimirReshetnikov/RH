import IPRADerivations.Algebra.FiniteSeries.QuadraticFrobeniusForms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedForm
import IPRADerivations.Algebra.FiniteSeries.EvaluationHalf

/-! # Compute both reduced tables at an odd ramified prime

The univariate square has order at least two. Halving its prefix
through degree two implements precisely the special first weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

def ramifiedExponentSeries (p F R S d C X : PTm n) :=
  let N := succ d
  let Y := linearFrobeniusSeries p F R S d X one
  halfPrefix p F N (jetAct p F R S N C (jetMul p F R S N Y Y)) (succ two)
ipra_subst ramifiedExponentSeries [subst_linearFrobeniusSeries,subst_halfPrefix,subst_jetAct,subst_jetMul]

theorem ramified_form_computed (p F R S d L M i C X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    let B := networkForm p F R S d L M i
    let ev := evalJet p F R S d (wordLength d L) B
    Γ ⊢[PRAAx] ramifiedForm p F R S d L M i C X
      (ev (linearFrobeniusSeries p F R S d X one)) (ev (ramifiedExponentSeries p F R S d C X)) := by
  have supp := network_form_support (Γ := Γ) p F R S d L M i
  have deg := network_form_homogeneous (Γ := Γ) p F R S d L M i
  have low := word_linear_vanish _ _ _ _ _ deg
  let Z := networkForm p F R S d L M i
  let N := wordLength d L
  let Y := linearFrobeniusSeries p F R S d X one
  have sol := eval_linear_frobenius p F R S d N X one Z (FiniteSeries.wordBlock d L)
    hp hF hR (le_refl _) low (le_refl _)
  have eq := sol.andE₂
  ipra_rw [pw_one p] at eq using [subst_jetAdd,subst_jetPower]
  have square := eval_half_square p F R S d L Z C Y hp.andE₁ hF hR odd supp deg
  exact .andI sol.andE₁ (.andI eq square)

#print axioms ramified_form_computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
