import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsRanges
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstSpecialization

/-! Kronecker evaluations of both word polynomials. The two bases and evaluation points may differ. -/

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
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum full_trace_height_sum forwardHeightBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_boxes (right : Bool) (N m S V r i : PTm n) :
    Γ ⊢[PRAAx] traceHeightSum (wordFilling right N m S V r i) r r ≐ traceHeightSum V r r := by
  refine (full_trace_height_sum _ _).eqTrans (Prf.eqTrans ?_ (full_trace_height_sum _ _).eqSymm)
  apply sum_congr_bounded forwardHeightBody forwardHeightBody
  ipra_enter [hj] using [subst_wordFilling]
  simp only [forwardHeightBody,inst2,subst_sndT,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact word_height _ _ _ _ _ _ _ _ hj

def wordPolynomial (right : Bool) (b N m S V r i : PTm n) :=
  fillingPolynomial (wordFilling right N m S V r i) b r
ipra_subst wordPolynomial

def powerSites (b z Q N m : PTm n) :=
  sites (powerVector b z (volume Q N m)) Q N m
ipra_subst powerSites

theorem word_polynomial (b z c w Q N m S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] inst2 pairedBody i (pairedData (powerSites b z Q N m) (powerSites c w Q m m) m S V r) ≐
      qmul (GaussianRationalHorner.evaluate (wordPolynomial false b N m S V r i) z)
        (GaussianRationalHorner.evaluate (wordPolynomial true c m m S V r i) w) :=
  (word_value _ _ _ _ _ _ _ _ _ layout fits hi).eqTrans (qmul_congr
    (power_specialization _ _ _ _ _ (left_word_labels _ _ _ _ _ _ _ layout fits hi))
    (power_specialization _ _ _ _ _ (right_word_labels _ _ _ _ _ _ _ layout fits hi)))

#print axioms word_boxes
#print axioms word_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
