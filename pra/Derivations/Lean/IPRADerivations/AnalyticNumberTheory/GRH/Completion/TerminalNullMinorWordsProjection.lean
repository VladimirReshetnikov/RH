import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsRecovery

/-! Column maps commute with the contraction over retained words. -/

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
open private right_dot_agreement horizonBound reconstructed_table from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem apply_right_at (D A B C R L M T i j : PTm n)
    (hd : Γ ⊢[PRAAx] coefficientAgreement D (pairing A B R L M) L M)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j T) :
    Γ ⊢[PRAAx] cell (rightMap D C L M T) i j ≐
      cell (pairing A (rightMap B C R M T) R L T) i j := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (dot_agreement _ _ _ _ _ _ _ hd hi).eqTrans ?_
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
    (right_map_assoc_at _ _ _ _ _ _ _ _ _ hi hj)

theorem apply_right (D A B C R L M T : PTm n)
    (hd : Γ ⊢[PRAAx] coefficientAgreement D (pairing A B R L M) L M) :
    Γ ⊢[PRAAx] coefficientAgreement (rightMap D C L M T)
      (pairing A (rightMap B C R M T) R L T) L T := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [hd] using [subst_coefficientAgreement,subst_pairing,subst_rightMap]
  exact recode_congr (apply_right_at _ _ _ _ _ _ _ _ _ _ hd hi hj)

theorem pairing_change_basis (D A B U C R L M T : PTm n)
    (hd : Γ ⊢[PRAAx] coefficientAgreement D (pairing A B R L M) L M)
    (hb : Γ ⊢[PRAAx] coefficientAgreement B (rightMap U C R T M) R M) :
    Γ ⊢[PRAAx] coefficientAgreement D (rightMap (pairing A U R L T) C L T M) L M := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [hd,hb] using [subst_coefficientAgreement,subst_pairing,subst_rightMap]
  refine (agreement_at _ _ _ _ _ _ hd hi hj).eqTrans (recode_congr ?_)
  refine (pairing_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (right_dot_agreement _ _ _ _ _ _ _ hb hj).eqTrans ?_
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
    (right_map_assoc_at _ _ _ _ _ _ _ _ _ hi hj).eqSymm

#print axioms apply_right_at
#print axioms apply_right
#print axioms pairing_change_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
