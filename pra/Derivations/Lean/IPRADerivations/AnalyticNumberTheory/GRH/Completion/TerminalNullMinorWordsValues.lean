import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsEvaluation

/-! Read every retained summand as a product of the two common-assignment filling values. -/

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
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open TerminalFillingMinorAction (selection_in_at)
open TerminalFillingKronecker (labelRange subst_labelRange)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange
  columnLabelRange columnLabelRangeAt)
open TerminalFillingSelectedSpecialization (selectLabels subst_selectLabels selected_label_at)
open GaussianRationalValueEquality (valueEqual)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem left_word_value (x Q N m S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] leftValue (sites x Q N m) m S V r i ≐
      fillingValue x (wordFilling false N m S V r i) r := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [layout,fits,hi] using [subst_slotLayout,subst_fitsSource,subst_wordCount,
    subst_choiceData,subst_fillingRadix,subst_retainedFillingWord,subst_records,
    subst_sites,subst_pairT,subst_wordFilling]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  exact (left_piece_at _ _ _ _ _ _ _ _ hi hj).eqTrans
    (left_word_piece _ _ _ _ _ _ _ _ _ layout fits hi hj)

theorem right_word_value (x Q N m S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] rightValue (sites x Q m m) m S V r i ≐
      fillingValue x (wordFilling true m m S V r i) r := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [layout,fits,hi] using [subst_slotLayout,subst_fitsSource,subst_wordCount,
    subst_choiceData,subst_fillingRadix,subst_retainedFillingWord,subst_records,
    subst_sites,subst_pairT,subst_wordFilling]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  exact (right_piece_at _ _ _ _ _ _ _ _ hi hj).eqTrans
    (right_word_piece _ _ _ _ _ _ _ _ _ layout fits hi hj)

theorem word_value (x y Q N m S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] inst2 pairedBody i (pairedData (sites x Q N m) (sites y Q m m) m S V r) ≐
      qmul (fillingValue x (wordFilling false N m S V r i) r)
        (fillingValue y (wordFilling true m m S V r i) r) :=
  (paired_at _ _ _ _ _ _ _).eqTrans (qmul_congr
    (left_word_value _ _ _ _ _ _ _ _ layout fits hi)
    (right_word_value _ _ _ _ _ _ _ _ layout fits hi))

#print axioms left_word_value
#print axioms right_word_value
#print axioms word_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
