import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDeterminantTermsGaussianEmbedding
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Core.EvalTactics

/-! # Constant polynomial matrices of prescribed width

Each rational entry becomes a descending coefficient list with the
scalar in the last slot. At every Gaussian argument, its polynomial
determinant evaluates to the embedded rational determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalConstantMatrix

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalHorner (evaluate hornerF horner_congr_entries)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup evaluate_congr)
open GaussianScalarDeterminant (evaluatedTable scalarCellsEqual scalarRowEqual scalar_det_congr
  evaluated_lookup determinant_evaluation_specialization)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open RationalGaussianEmbedding (embed embed_canonical embed_congr scalarZero)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open RationalPolynomialBuffersGaussianEmbedding (leftPad pad_length pad_lookup
  pad_coefficient_before pad_coefficient_after pad_embedding)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable table_cell embedded_shape coefficients_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def buffer (a d : PTm n) := leftPad (singleton a) d

private def body : PTm 3 := buffer (cell (fstT (var 2)) (var 0) (var 1)) (sndT (var 2))

def padded (A r d : PTm n) := table body r r (pairT A d)

ipra_subst buffer
ipra_subst padded

theorem padded_at (A r d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (padded A r d) i j ≐ buffer (cell A i j) d := by
  refine (table_lookup body r r (pairT A d) i j hi hj).eqTrans ?_
  ipra_eval [body]

private theorem width (a d : PTm n) : Γ ⊢[PRAAx] d + length (singleton a) ≐ succ d :=
  (congrAdd (.eqRefl d) (singleton_length a)).eqTrans (succ_eq_add_one d).eqSymm

theorem buffer_length (a d : PTm n) : Γ ⊢[PRAAx] length (buffer a d) ≐ succ d :=
  (pad_length _ _).eqTrans (width a d)

theorem buffer_before (a d i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (buffer a d) i ≐ scalarZero := by
  have h := lt_congr (.eqRefl _) (width a d).eqSymm (lt_of_lt_of_le hi (le_succ_self _))
  exact (pad_lookup _ _ _ h).eqTrans (pad_coefficient_before _ _ _ hi)

theorem buffer_last (a d : PTm n) : Γ ⊢[PRAAx] entry (buffer a d) d ≐ a := by
  have h := le_congr (.eqRefl _) (width (Γ := Γ) a d).eqSymm (le_refl _)
  exact (pad_lookup _ _ _ h).eqTrans ((pad_coefficient_after _ _ _ (le_refl d)).eqTrans
    ((entry_congr (.eqRefl _) (monus_self d)).eqTrans (singleton_lookup a)))

/-- Leading zero coefficients preserve evaluation even at a nonreal argument. -/
theorem pad_evaluate (C d z : PTm n) : Γ ⊢[PRAAx]
    evaluate (coefficients (leftPad C d) (d + length C)) z ≐
      evaluate (coefficients C (length C)) z := by
  have size := (GaussianRationalPolynomialBuffers.pad_length (Γ := Γ) (coefficients C (length C)) d).eqTrans
    (congrAdd (.eqRefl d) (coefficients_length _ _))
  refine Prf.eqTrans ?_ (GaussianRationalPolynomialBuffers.pad_evaluation (coefficients C (length C)) d z)
  refine (congrAp3 hornerF (coefficients_length _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (congrAp3 hornerF size (.eqRefl _) (.eqRefl _)).eqSymm)
  refine horner_congr_entries _ _ _ _ _ ?_ (le_refl _)
  ipra_enter [hi]
  exact (coefficient_lookup _ _ _ hi).eqTrans (pad_embedding _ _ _ hi)

theorem buffer_evaluation (a d z : PTm n) :
    Γ ⊢[PRAAx] evaluate (coefficients (buffer a d) (succ d)) z ≐ embed a := by
  refine (evaluate_congr (coefficients_congr (.eqRefl _) (width a d).eqSymm) (.eqRefl z)).eqTrans ?_
  refine (pad_evaluate (singleton a) d z).eqTrans ?_
  have len := (coefficients_length (Γ := Γ) (singleton a) (length (singleton a))).eqTrans (singleton_length _)
  have bound := le_congr (.eqRefl one) (singleton_length (Γ := Γ) a).eqSymm (le_refl one)
  have first := (coefficient_lookup (singleton a) _ zero bound).eqTrans (embed_congr (singleton_lookup a))
  exact (GaussianRationalSyntheticCoefficientValues.singleton_evaluation _ _ len).eqSymm.eqTrans
    ((recode_congr first).eqTrans (recode_eq _ (embed_canonical _)))

theorem evaluated_at (A r d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (evaluatedTable (embeddedTable (padded A r d) r d) r z) i j ≐ embed (cell A i j) := by
  have h := (table_cell (padded A r d) r d i j hi hj).eqTrans
    (coefficients_congr (padded_at _ _ _ _ _ hi hj) (.eqRefl _))
  exact (evaluated_lookup _ _ _ _ _ hi hj).eqTrans
    ((evaluate_congr h (.eqRefl _)).eqTrans (buffer_evaluation _ _ _))

theorem evaluated (A r d z : PTm n) : Γ ⊢[PRAAx]
    scalarCellsEqual (evaluatedTable (embeddedTable (padded A r d) r d) r z) (matrix A r r) r := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj]
  exact value_equal_of_code ((evaluated_at _ _ _ _ _ _ hi hj).eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm)

theorem determinant_evaluation (A r d z : PTm n) : Γ ⊢[PRAAx]
    evaluate (GaussianPolynomialDeterminant.determinant (embeddedTable (padded A r d) r d) r d) z ≐
      embed (determinant A r) :=
  (determinant_evaluation_specialization _ _ _ _ (embedded_shape _ _ _)).eqTrans
    ((scalar_det_congr _ _ _ (evaluated A r d z)).eqTrans (determinant_embedding A r).eqSymm)

#print axioms determinant_evaluation

end LeanProofs.IPRA.Analysis.RationalConstantMatrix
