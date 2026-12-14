import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFormSquare
import IPRADerivations.Algebra.FiniteSeries.ScaledDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedExponent
import IPRADerivations.Algebra.FiniteSeries.GapCutoff
import IPRADerivations.Algebra.FiniteSeries.GapRescale

/-! The ramified curve equations on a rescaled network form.

The first square carries half the diagonal weight. The other diagonal
terms have weight C and every positive gap has weight C+C, before
the common argument scale is raised to the degree of each term. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open ModularArithmetic (halfUnit subst_halfUnit)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedTable (p F R S t C X : PTm n) :=
  rescaledGaps p F R S (fullGaps (succ t)) (diagonalWeights p F (succ t) C (coeffScale p F (halfUnit p) C)) (succ (succ t)) (succ t) X
ipra_subst ramifiedTable [subst_rescaledGaps,subst_fullGaps,subst_diagonalWeights,subst_coeffScale,subst_halfUnit]

def ramifiedForm (p F R S d L M h C X Y E : PTm n) :=
  let N := wordLength d L
  let a := FiniteSeries.wordBlock d L
  let A := jetAct p F R S N X (networkForm p F R S d L M h)
  jetVanish p F N Y a ⋏
    (Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y p)) ⋏
    doubleBelow p F N E (jetAct p F R S N C (jetMul p F R S N Y Y)) (a+a+a) ⋏
    (jetAdd p F N (jetZero p F N) E ≐ E)
ipra_subst ramifiedForm [subst_wordLength,subst_wordBlock,subst_jetAct,subst_networkForm,
  subst_jetVanish,subst_jetAdd,subst_jetPower,subst_doubleBelow,subst_jetMul,subst_jetZero]

theorem ramified_form_gaps (p F R S d L M h C X Y E t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hT : Γ ⊢[PRAAx] le (succ t) d) (cut : Γ ⊢[PRAAx] lt d (pw p (succ t))) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (data : Γ ⊢[PRAAx] ramifiedForm p F R S d L M h C X Y E) :
    let N := wordLength d L
    let A := networkForm p F R S d L M h
    Γ ⊢[PRAAx] E ≐ gapSeries p F R S N A (fullGaps (succ t)) (ramifiedTable p F R S t C X) (succ (succ t)) d := by
  intro N A
  unfold ramifiedForm at data
  dsimp only at data
  ipra_rcases data as ⟨hY,eqn,factor,norm⟩
  have ord := network_form_vanish (Γ := Γ) p F R S d L M h
  have scaled := jet_vanish_act p F R S N X A _ ord
  have last := word_cut_at d L p (succ t) cut
  refine (ramified_exponent _ _ _ _ _ _ _ _ _ _ _ hp hF hR scaled hY last eqn
    (scaled_form_square _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR) odd factor norm).eqTrans ?_
  refine (gap_scaled_diagonal _ _ _ _ _ _ _ _ (halfUnit p) hp.andE₁ hF hR).eqTrans ?_
  refine (gap_series_rescale _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans ?_
  exact (gap_series_cut _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) ord last hT).eqSymm

#print axioms ramified_form_gaps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
