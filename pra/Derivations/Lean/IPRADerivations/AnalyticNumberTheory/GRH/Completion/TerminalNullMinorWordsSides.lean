import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsPieces

/-! Separate the two products at a retained ordinal. Evaluating either
one needs only its own site matrices and the common shape. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalMatrixFiniteSums (scalarData scalarFields subst_scalarData subst_scalarFields scalar_fields_at)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at tupleData
  subst_tupleData subst_choiceData)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selectionIn subst_selectionIn)
open TerminalFillingProductAction (columnData subst_columnData columnValid subst_columnValid fillingValid
  subst_fillingValid dimension subst_dimension height subst_height fillingProduct filling_action_mul
  fillingRadix subst_fillingRadix actionSummand leftFillingTerm rightFillingTerm separated_read
  retainedFillingCount subst_retainedFillingCount retainedFillingWord subst_retainedFillingWord
  compactActionData subst_compactActionData compact_right_minor_at compact_rows_in_range)
open TerminalRowMinor (rowSelectionTable subst_rowSelectionTable row_selection_at)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_body_at scalar_dot_canonical scalar_dot_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq recode_canonical)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalValueEquality (value_equal_of_code equal_values_of_recode_equal)
open TerminalFillingProductAction (sameColumnShape selection_transport filling_radix_of_shape
  retained_count_of_shape retained_word_of_shape)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianRationalTupleExpansion (subst_choiceProduct)
open GaussianRationalFiniteSum (sum_index_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def side (f : PTm 3) (X Y m S V r i : PTm n) :=
  let F := records X Y m S V r
  choiceProduct f (fillingRadix F r) r (retainedFillingWord F r i) F
ipra_subst side

def leftValue (X m S V r i : PTm n) := side leftFillingTerm X zero m S V r i
def rightValue (Y m S V r i : PTm n) := side rightFillingTerm zero Y m S V r i
ipra_subst leftValue
ipra_subst rightValue

theorem left_side (X Y m S V r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] side leftFillingTerm X Y m S V r i ≐ leftValue X m S V r i := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hi] using [subst_wordCount,subst_choiceData,subst_fillingRadix,
    subst_retainedFillingWord,subst_records]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  exact (left_piece_at _ _ _ _ _ _ _ _ hi hj).eqTrans (left_piece_at _ _ _ _ _ _ _ _ hi hj).eqSymm

theorem right_side (X Y m S V r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] side rightFillingTerm X Y m S V r i ≐ rightValue Y m S V r i := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hi] using [subst_wordCount,subst_choiceData,subst_fillingRadix,
    subst_retainedFillingWord,subst_records]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  exact (right_piece_at _ _ _ _ _ _ _ _ hi hj).eqTrans (right_piece_at _ _ _ _ _ _ _ _ hi hj).eqSymm

theorem retained_summand (X Y m S V r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] inst2 compactBody i (compactActionData (records X Y m S V r) r) ≐
      qmul (leftValue X m S V r i) (rightValue Y m S V r i) :=
  (compact_read _ _ _).eqTrans (qmul_congr (left_side _ _ _ _ _ _ _ hi) (right_side _ _ _ _ _ _ _ hi))

#print axioms left_side
#print axioms right_side
#print axioms retained_summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
