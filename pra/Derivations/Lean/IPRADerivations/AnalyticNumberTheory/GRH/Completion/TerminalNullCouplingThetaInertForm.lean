import IPRADerivations.Algebra.FiniteSeries.GapPrecision
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedExponent
import IPRADerivations.Algebra.FiniteSeries.GapCutoff
import IPRADerivations.Algebra.FiniteSeries.GapRescale

/-! The inert curve equations on a rescaled network form.

Choose any cutoff T with T ≤ d < p^T. The coefficients and the odd
gap list are independent of the row h. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inertTable (p F R S T C X : PTm n) :=
  rescaledGaps p F R S (positiveGaps two T) (uniformGaps T C) T T X
ipra_subst inertTable [subst_rescaledGaps,subst_positiveGaps,subst_uniformGaps]

def inertForm (p F R S d L M h C X Y E : PTm n) :=
  let N := wordLength d L
  let a := FiniteSeries.wordBlock d L
  let A := jetAct p F R S N X (networkForm p F R S d L M h)
  jetVanish p F N Y a ⋏
    (Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y (pw p two))) ⋏
    (E ≐ jetAct p F R S N C (jetPower p F R S N Y (succ p)))
ipra_subst inertForm [subst_wordLength,subst_wordBlock,subst_jetAct,subst_networkForm,
  subst_jetVanish,subst_jetAdd,subst_jetPower,pw]

theorem inert_form_gaps (p F R S d L M h C X Y E T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (cut : Γ ⊢[PRAAx] lt d (pw p T))
    (data : Γ ⊢[PRAAx] inertForm p F R S d L M h C X Y E) :
    let N := wordLength d L
    let A := networkForm p F R S d L M h
    Γ ⊢[PRAAx] E ≐ gapSeries p F R S N A (positiveGaps two T) (inertTable p F R S T C X) T d := by
  intro N A
  unfold inertForm at data
  dsimp only at data
  ipra_rcases data as ⟨hY,eqn,factor⟩
  have ord := network_form_vanish (Γ := Γ) p F R S d L M h
  have scaled := jet_vanish_act p F R S N X A _ ord
  have last := word_cut_at d L p T cut
  refine (inert_exponent _ _ _ _ _ _ _ _ _ _ _ hp hF hR scaled hY last eqn
    factor).eqTrans ?_
  refine (gap_progression _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans ?_
  refine (gap_series_rescale _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans ?_
  exact gap_series_agree _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)
    ord last (word_cut_at d L p d (Valuation.lt_pw hp.andE₁ d))

#print axioms inert_form_gaps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
