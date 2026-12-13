import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsClosed

/-! Allow the right grid to include the chosen source basis as well as all retained words.
This matches the common horizon used by the terminal Weyl coefficient construction. -/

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
open TerminalFillingPolynomialRows (commonHorizon subst_commonHorizon)
open private common_bound_right reconstructed_table from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem common_recovery (F B b r count T : PTm n) :
    let H := commonHorizon B F b r T count
    Γ ⊢[PRAAx] coefficientAgreement (coefficientTable F b r count H)
      (recover (fillingGrid F b r count H) count H) count (succ H) :=
  reconstructed_table _ _ _ _ _ (common_bound_right B F b r T count)

theorem recover_common (D F G B b c r count T : PTm n)
    (h : Γ ⊢[PRAAx] coefficientAgreement D
      (pairing (fillingGrid F b r count (listHorizon F b r count))
        (fillingGrid G c r count (commonHorizon B G c r T count)) count
        (succ (listHorizon F b r count)) (succ (commonHorizon B G c r T count)))
      (succ (listHorizon F b r count)) (succ (commonHorizon B G c r T count))) :
    let H := listHorizon F b r count
    let K := commonHorizon B G c r T count
    Γ ⊢[PRAAx] coefficientAgreement (recoverBoth D H K)
      (pairing (nativeCoefficients F b r count) (coefficientTable G c r count K)
        count (succ H) (succ K)) (succ H) (succ K) := by
  have a := interpolate_pairing _ _ _ _ _ _ _ h (common_recovery G B c r count T)
  have u := transpose_pairing _ _ _ _ _ _ a
  have v := interpolate_pairing _ _ _ _ _ _ _ u (list_recovery F b r count)
  exact transpose_pairing _ _ _ _ _ _ v

theorem common_coefficients (b c Q N m S V r B T : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    let R := wordCount m V r
    let G := family true m m S V r
    let H := horizon false b N m S V r
    let K := commonHorizon B G c r T R
    Γ ⊢[PRAAx] coefficientAgreement (recoverBoth (minorGrid b c Q N m S V r H K) H K)
      (pairing (coefficients false b N m S V r) (coefficientTable G c r R K)
        R (succ H) (succ K)) (succ H) (succ K) :=
  recover_common _ (family false N m S V r) (family true m m S V r) B b c r (wordCount m V r) T
    (minor_grid_factorization b c Q N m S V r _ _ layout fits)

#print axioms common_recovery
#print axioms recover_common
#print axioms common_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
