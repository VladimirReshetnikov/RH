import IPRADerivations.Algebra.FiniteSeries.QuadraticFrobenius
import IPRADerivations.Algebra.FiniteSeries.MatrixForms
import IPRADerivations.Algebra.FiniteSeries.EvaluationFrobenius
import IPRADerivations.Algebra.FiniteSeries.LinearOrder
import IPRADerivations.Algebra.FiniteSeries.GapPrecision
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.Algebra.FiniteSeries.GapCutoff
import IPRADerivations.Algebra.FiniteSeries.GapRescale

/-! # Evaluate the quadratic Frobenius equation on a matrix row

The odd gaps and their coefficients are independent of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def inertTable (p F R S T C X : PTm n) :=
  rescaledGaps p F R S (positiveGaps two T) (uniformGaps T C) T T X
omit [Coefficients] in
ipra_subst inertTable [subst_rescaledGaps,subst_positiveGaps,subst_uniformGaps]

def inertForm (p F R S d L M h C X Y E : PTm n) :=
  let N := wordLength d L
  let a := FiniteSeries.wordBlock d L
  let A := jetAct p F R S N X (networkForm p F R S d L M h)
  jetVanish p F N Y a ⋏
    (Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y (pw p two))) ⋏
    (E ≐ jetAct p F R S N C (jetPower p F R S N Y (succ p)))
omit [Coefficients] in
ipra_subst inertForm [subst_wordLength,subst_wordBlock,subst_jetAct,subst_networkForm,
  subst_jetVanish,subst_jetAdd,subst_jetPower,pw]

variable [ModularCoefficients]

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

#print axioms inert_form_gaps
#print axioms inert_form_computed

end LeanProofs.IPRA.Algebra.FiniteSeries
