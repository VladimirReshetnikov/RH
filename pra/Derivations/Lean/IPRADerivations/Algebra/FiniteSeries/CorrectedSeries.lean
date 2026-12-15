import IPRADerivations.Algebra.FiniteSeries.ClearedFactorDivision
import IPRADerivations.Algebra.FiniteSeries.ClearedWeightedProduct
import IPRADerivations.Algebra.FiniteSeries.ExponentialEvaluation
import IPRADerivations.Algebra.FiniteSeries.EvaluationDivisibility
import IPRADerivations.Algebra.FiniteSeries.MatrixTaylorOrder
import IPRADerivations.Algebra.FiniteSeries.MatrixQuotient
import IPRADerivations.Algebra.FiniteSeries.MatrixPrograms
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Algebra.FiniteSeries.LinearOrder

/-! # Remove an exponential before substituting the matrix rows -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def correctedSeries (f : PTm 2) (p k F R S X d Y x : PTm n) :=
  let q := pw p k
  let A := jetScale q F (succ d) (pred q) (sequence f (succ d) x)
  let B := jetWeights (pw (fstT (var 1)) (monus (var 0) (sndT (var 1)))) q F (succ d) (pairT p two) A
  jetMul q F R S (succ d) Y (orderExp p k F R S X (succ d) B (quo d two))
omit [Coefficients] in
ipra_subst correctedSeries [subst_jetMul,subst_orderExp,subst_jetWeights,subst_jetScale,
  subst_sequence,pw,quo]

variable [ModularCoefficients]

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

variable [CoordinateCoefficients]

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

#print axioms eval_corrected_series
#print axioms corrected_row_factor
#print axioms correction_factors

end LeanProofs.IPRA.Algebra.FiniteSeries
