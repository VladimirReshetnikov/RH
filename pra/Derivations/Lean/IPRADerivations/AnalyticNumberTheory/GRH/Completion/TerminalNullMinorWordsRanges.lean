import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsEvaluation

/-! Both compiled fillings have bounded labels at every retained word. -/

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

theorem left_word_labels (Q N m S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] columnsLabelRange (wordFilling false N m S V r i) r (volume Q N m) := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hj,ha,hk] with [layout,fits,hi] using [subst_slotLayout,subst_fitsSource,
    subst_wordCount,subst_wordFilling,subst_volume]
  have col := layout_at _ _ _ _ _ (var 2) layout hj
  have rows := rows_in _ _ _ _ (var 2) fits hi hj
  exact record_label_lt _ _ _ _ _ (var 2) _ _ _ (var 1) (var 0) col.andE₁
    col.andE₂.andE₂ rows (word_column false _ _ _ _ _ _ _ hj) ha hk

theorem right_word_labels (Q N m S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] columnsLabelRange (wordFilling true m m S V r i) r (volume Q m m) := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hj,ha,hk] with [layout,fits,hi] using [subst_slotLayout,subst_fitsSource,
    subst_wordCount,subst_wordFilling,subst_volume]
  have col := layout_at _ _ _ _ _ (var 2) layout hj
  have rows := rows_in _ _ _ _ (var 2) fits hi hj
  exact record_label_lt _ _ _ _ _ (var 2) _ _ _ (var 1) (var 0) col.andE₁
    rows (initial_in _ _ (fits_at _ _ _ _ fits hj)) (word_column true _ _ _ _ _ _ _ hj) ha hk

#print axioms left_word_labels
#print axioms right_word_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
