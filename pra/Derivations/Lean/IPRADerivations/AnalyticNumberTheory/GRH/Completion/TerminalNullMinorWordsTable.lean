import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsSamples

/-! The literal minor-product table on two independent finite grids. -/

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
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid filling_grid_at
  interpolationMatrix subst_interpolationMatrix coefficients_from_grid_at)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable rowPolynomial
  subst_rowPolynomial bufferDegree subst_bufferDegree)
open GaussianRationalMonicReduction (evaluate_congr)
open TerminalFillingPolynomialRows (listHorizon subst_listHorizon degree_le_list_horizon)
open GaussianRationalRightMapComposition (right_map_assoc_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridCell (b c Q N m S V r z w : PTm n) :=
  minorProd (powerSites b (gridPoint z) Q N m) (powerSites c (gridPoint w) Q m m) m S V r
ipra_subst gridCell

def gridTableBody : PTm 3 :=
  let a := fstT (fstT (var 2))
  let u := sndT (fstT (var 2))
  let t := fstT (sndT (var 2))
  let v := sndT (sndT (var 2))
  gridCell (fstT a) (sndT a) (fstT u) (sndT u) (fstT t) (sndT t) (fstT v) (sndT v) (var 0) (var 1)

def minorGrid (b c Q N m S V r H K : PTm n) :=
  table gridTableBody (succ H) (succ K)
    (pairT (pairT (pairT b c) (pairT Q N)) (pairT (pairT m S) (pairT V r)))
ipra_subst minorGrid

theorem minor_grid_at (b c Q N m S V r H K z w : PTm n)
    (hz : Γ ⊢[PRAAx] lt z (succ H)) (hw : Γ ⊢[PRAAx] lt w (succ K)) :
    Γ ⊢[PRAAx] cell (minorGrid b c Q N m S V r H K) z w ≐ gridCell b c Q N m S V r z w := by
  let p := pairT (pairT b c) (pairT Q N)
  let q := pairT (pairT m S) (pairT V r)
  refine (table_lookup gridTableBody _ _ (pairT p q) _ _ hz hw).eqTrans ?_
  simp only [gridTableBody,subst_gridCell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have a := fst_pair (Γ := Γ) p q
  have d := snd_pair (Γ := Γ) p q
  ipra_congr (gridCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) : PTm 10)
    with [a.fstE.fstE,a.fstE.sndE,a.sndE.fstE,a.sndE.sndE,d.fstE.fstE,d.fstE.sndE,
      d.sndE.fstE,d.sndE.sndE,.eqRefl z,.eqRefl w] using [subst_gridCell]

#print axioms minor_grid_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
