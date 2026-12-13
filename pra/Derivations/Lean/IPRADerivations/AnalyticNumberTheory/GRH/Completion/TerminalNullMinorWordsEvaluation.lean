import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsProduct

/-! Both factors at a retained word are evaluations of genuine column fillings. -/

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

theorem layout_at (Q N S V r j : PTm n) (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (hj : Γ ⊢[PRAAx] lt j r) : Γ ⊢[PRAAx] slotRecord Q N (entry S j) (entry V j) := by
  ipra_elim layout at j with [hj] using [slotLayout,subst_slotRecord,subst_entry]

theorem evaluated_record (x F j A h : PTm n) (e : Γ ⊢[PRAAx] entry F j ≐ pairT A h) :
    Γ ⊢[PRAAx] inst2 evaluateBody j (pairT x F) ≐ scalarDet (evaluation x A h) h := by
  refine (evaluate_at _ _ _).eqTrans ?_
  unfold columnValue
  ipra_congr (scalarDet (evaluation (var 0) (var 1) (var 2)) (var 2) : PTm 3)
    with [.eqRefl x,e.fstE,e.sndE] using [subst_scalarDet,subst_evaluation]

theorem left_word_piece (x Q N m S V r i j : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] leftPiece (sites x Q N m) m S V r i j ≐
      inst2 evaluateBody j (pairT x (wordFilling false N m S V r i)) := by
  have col := layout_at Q N S V r j layout hj
  have rows := rows_in m V r i j fits hi hj
  refine Prf.eqTrans ?_ (evaluated_record x _ _ _ _ (word_column false N m S V r i j hj)).eqSymm
  exact left_det x Q N m (entry S j) (fstT (entry V j)) _ _ col.andE₁ col.andE₂.andE₂
    rows (fits_at _ _ _ _ fits hj)

theorem right_word_piece (y Q N m S V r i j : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rightPiece (sites y Q m m) m S V r i j ≐
      inst2 evaluateBody j (pairT y (wordFilling true m m S V r i)) := by
  have col := layout_at Q N S V r j layout hj
  have rows := rows_in m V r i j fits hi hj
  refine Prf.eqTrans ?_ (evaluated_record y _ _ _ _ (word_column true m m S V r i j hj)).eqSymm
  exact right_det y Q m (entry S j) _ _ col.andE₁ rows (fits_at _ _ _ _ fits hj)

#print axioms layout_at
#print axioms evaluated_record
#print axioms left_word_piece
#print axioms right_word_piece

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
