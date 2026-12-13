import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsShape
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsCompact

/-! Expand the original rectangular minor product over retained
increasing words. The only size restriction is that each column fits
the source dimension. Target row labels need not lie below that dimension. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compiled_product (X Y m S V r : PTm n) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] TerminalFillingProductAction.fillingProduct (records X Y m S V r) r ≐
      minorProd X Y m S V r := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [fits] using [subst_fitsSource,subst_records,subst_actionData]
  exact (record_minor _ _ _ _ _ _ _ hj (fits_at _ _ _ _ fits hj)).eqTrans
    (minor_product_at _ _ _ _ _ _ _ _).eqSymm

theorem minor_product_compact (X Y m S V r : PTm n) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] minorProd X Y m S V r ≐ compactSum (records X Y m S V r) r :=
  (compiled_product _ _ _ _ _ _ fits).eqSymm.eqTrans
    (compact_action _ _ (valid_records _ _ _ _ _ _ fits))

#print axioms compiled_product
#print axioms minor_product_compact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
