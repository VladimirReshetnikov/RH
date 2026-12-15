import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedFactors
import IPRADerivations.Algebra.FiniteSeries.MatrixQuotient

/-! # Factor every row using divisibility of one corrected series -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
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

theorem corrected_row_factor (f : PTm 2) (p k F R S X d L Y x M i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p k) F x)
    (div : Γ ⊢[PRAAx] indexDivisible p F (succ d) (correctedSeries f p k F R S X d Y x)) :
    let q := pw p k
    let Z := networkForm q F R S d L M i
    let E := evalJet q F R S d (wordLength d L) Z
    let W := quotientWords p F d L (E (correctedSeries f p k F R S X d Y x))
    let A := taylorAt f q F R S (wordLength d L) (succ d) Z x
    Γ ⊢[PRAAx] E Y ≐ clearedProduct p k F R S X d L W A (quo d two) := by
  intro q Z E W A
  have mask := network_form_support (Γ := Γ) q F R S d L M i
  have hom := network_form_homogeneous (Γ := Γ) q F R S d L M i
  have ord := matrix_correction_order f q F R S d L M x i low
  have eq := eval_corrected_series f p k F R S X d L Y x Z hp hq hF hR mask hom low
  have test := degree_divisible_eval p k F R S d L Z (correctedSeries f p k F R S X d Y x) hp hk
    mask hom (jet_scale_one_product _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)) div
  unfold W E
  ipra_rw [eq] at test using [subst_degreeDivisible]
  ipra_rw [eq] using [subst_clearedProduct,subst_quotientWords]
  exact factor_of_divisibility _ _ _ _ _ _ _ _ _ _ hp hq hF hR ord.andE₁ ord.andE₂
    (taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) mask)
    (eval_jet_unit_right _ _ _ _ _ _ _ _ hq hF hR) test

theorem correction_factors (f : PTm 2) (p k F R S X d L Y x M H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p k) F x)
    (div : Γ ⊢[PRAAx] indexDivisible p F (succ d) (correctedSeries f p k F R S X d Y x)) :
    let q := pw p k
    let h := evalFormBody matrixRowBody
    let V := tripleData q F R S d L Y (formData q F R S d L M)
    let B := tripleData q F R S d L M x
    let U := tripleData q F R S d L M (pairT p (correctedSeries f p k F R S X d Y x))
    Γ ⊢[PRAAx] factorMatches h (matrixTaylorBody f) matrixQuotientBody p k F R S X d L H V B U := by
  dsimp only [factorMatches]
  ipra_enter [_hi] with [hp,hk,hq,hF,hR,low,div] using [subst_prime,pw,subst_tripleData,
    subst_formData,subst_correctionOrder,subst_indexDivisible,subst_correctedSeries]
  ipra_rw [eval_form_body,matrix_row_at,matrix_quotient_at,matrix_taylor_body_at] using
    [subst_evalJet,subst_clearedProduct]
  exact corrected_row_factor f _ _ _ _ _ _ _ _ _ _ _ _ hp hk hq hF hR low div

#print axioms corrected_row_factor
#print axioms correction_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
