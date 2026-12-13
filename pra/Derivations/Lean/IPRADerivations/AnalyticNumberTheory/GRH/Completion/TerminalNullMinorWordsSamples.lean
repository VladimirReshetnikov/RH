import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsFamily

/-! On a pair of Kronecker grids the minor product factors through the two native filling grids. -/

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

def samples (right : Bool) (b N m S V r H : PTm n) :=
  fillingGrid (family right N m S V r) b r (wordCount m V r) H
ipra_subst samples

theorem sample_at (right : Bool) (b N m S V r H i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hk : Γ ⊢[PRAAx] lt k (succ H)) :
    Γ ⊢[PRAAx] cell (samples right b N m S V r H) i k ≐
      GaussianRationalHorner.evaluate (wordPolynomial right b N m S V r i) (gridPoint k) :=
  (filling_grid_at _ _ _ _ _ _ _ hi hk).eqTrans
    ((TerminalFillingPolynomialProduct.filling_polynomial_value _ _ _ _).eqSymm.eqTrans
      (evaluate_congr (family_polynomial _ _ _ _ _ _ _ _ hi) (.eqRefl _)))

theorem grid_value (b c Q N m S V r H K z w : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hz : Γ ⊢[PRAAx] lt z (succ H)) (hw : Γ ⊢[PRAAx] lt w (succ K)) :
    Γ ⊢[PRAAx] minorProd (powerSites b (gridPoint z) Q N m)
      (powerSites c (gridPoint w) Q m m) m S V r ≐
      scalarDot (transpose (samples false b N m S V r H) (wordCount m V r) (succ H))
        (samples true c m m S V r K) (wordCount m V r) z w := by
  refine (minor_prod_eq_sum _ _ _ _ _ _ fits).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [layout,fits,hz,hw] using [subst_slotLayout,subst_fitsSource,subst_wordCount,
    subst_pairedData,subst_powerSites,subst_gridPoint,subst_scalarData,subst_transpose,subst_samples]
  refine (word_polynomial _ _ _ _ _ _ _ _ _ _ _ layout fits hi).eqTrans ?_
  refine Prf.eqTrans (qmul_congr ?_ ?_) (scalar_body_at _ _ _ _ _).eqSymm
  · exact ((transpose_lookup _ _ _ _ _ hz hi).eqTrans
      (sample_at false _ _ _ _ _ _ _ _ _ hi hz)).eqSymm
  · exact (sample_at true _ _ _ _ _ _ _ _ _ hi hw).eqSymm

#print axioms sample_at
#print axioms grid_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
