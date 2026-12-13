import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsBasis

/-! Closed iPRA derivations for the retained-word and source-basis identities. -/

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

theorem direction_product_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
    (let X := var 0
     let Y := var 1
     let G := var 2
     let C := var 3
     let m := var 4
     let Q := var 5
     let N := var 6
     let S := var 7
     let V := var 8
     let r := var 9
     slotLayout Q N S V r ⟶ fitsSource m V r ⟶
       fillingValue (assignment X Y G C m Q N) (slotFilling N S V r) r ≐
         qmul (factorProduct G C S V r) (retainedSum X Y m S V r)) :=
  closeUniv 10 (.impI (.impI (direction_product_expansion _ _ _ _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem minor_coefficients_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (let b := var 0
     let c := var 1
     let Q := var 2
     let N := var 3
     let m := var 4
     let S := var 5
     let V := var 6
     let r := var 7
     let L := succ (horizon false b N m S V r)
     let M := succ (horizon true c m m S V r)
     slotLayout Q N S V r ⟶ fitsSource m V r ⟶
       coefficientAgreement (minorCoefficients b c Q N m S V r)
         (pairing (coefficients false b N m S V r) (coefficients true c m m S V r)
           (wordCount m V r) L M) L M) :=
  closeUniv 8 (.impI (.impI (minor_coefficients _ _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem minor_basis_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (let b := var 0
     let c := var 1
     let Q := var 2
     let N := var 3
     let m := var 4
     let S := var 5
     let V := var 6
     let r := var 7
     let C := var 8
     let T := var 9
     let U := var 10
     slotLayout Q N S V r ⟶ fitsSource m V r ⟶ independent c m S V r C T ⟶
       spans c m S V r C T U ⟶ basisIdentity b c Q N m S V r C T) :=
  closeUniv 11 (.impI (.impI (.impI (.impI (minor_basis _ _ _ _ _ _ _ _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

#print axioms direction_product_closed
#print axioms minor_coefficients_closed
#print axioms minor_basis_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
