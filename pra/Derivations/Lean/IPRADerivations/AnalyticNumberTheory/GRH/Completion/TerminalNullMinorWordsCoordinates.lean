import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsProjection

/-! Compute the intrinsic projection from any spanning presentation in an independent source family. -/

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
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement
  equalRow agreement_at dot_agreement)
open GaussianRationalPowerAlgebra (qmul_commutative)
open TerminalWeylCoefficientSplit (fillingCoordinates subst_fillingCoordinates coordinate_readback)
open GaussianRationalFullRowInverse (inverse subst_inverse)
open GaussianRationalRankNullityCriterion (rank subst_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_agreement (A B R L : PTm n)
    (h : Γ ⊢[PRAAx] coefficientAgreement A B R L) :
    Γ ⊢[PRAAx] coefficientAgreement B A R L := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [h] using [subst_coefficientAgreement]
  exact (agreement_at _ _ _ _ _ _ h hi hj).eqSymm

theorem coordinate_agreement (B C U R T M : PTm n)
    (hr : Γ ⊢[PRAAx] rank (transpose C T M) M T ≐ T)
    (hb : Γ ⊢[PRAAx] coefficientAgreement B (rightMap U C R T M) R M) :
    Γ ⊢[PRAAx] coefficientAgreement U (fillingCoordinates B C R T M) R T := by
  have sym := reverse_agreement _ _ _ _ hb
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [hr,sym] using [subst_coefficientAgreement,subst_rank,
    subst_transpose,subst_rightMap,subst_fillingCoordinates]
  exact ((recode_congr (coordinate_readback _ _ _ _ _ _ _ _ hr sym hi hj)).eqTrans
    (recode_eq _ (recode_canonical _))).eqSymm

theorem coordinate_span (B C U R T M : PTm n)
    (hr : Γ ⊢[PRAAx] rank (transpose C T M) M T ≐ T)
    (hb : Γ ⊢[PRAAx] coefficientAgreement B (rightMap U C R T M) R M) :
    Γ ⊢[PRAAx] coefficientAgreement B (rightMap (fillingCoordinates B C R T M) C R T M) R M := by
  have e := coordinate_agreement B C U R T M hr hb
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [hb,e] using [subst_coefficientAgreement,subst_rightMap,
    subst_fillingCoordinates]
  refine (agreement_at _ _ _ _ _ _ hb hi hj).eqTrans (recode_congr ?_)
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((dot_agreement _ _ _ _ _ _ _ e hi).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)

#print axioms reverse_agreement
#print axioms coordinate_agreement
#print axioms coordinate_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
