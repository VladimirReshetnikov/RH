import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsPaired
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsExpansion

/-! The expansion over intermediate increasing choices, at all sites
simultaneously, evaluates the original rectangular product. -/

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
open GaussianRationalTupleExpansion (subst_choiceProduct)
open GaussianRationalFiniteSum (sum_index_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_prod_eq_sum (X Y m S V r : PTm n) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] minorProd X Y m S V r ≐ retainedSum X Y m S V r := by
  refine (minor_product_compact _ _ _ _ _ _ fits).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_index_congr compactBody
    (count_records X Y m S V r) (.eqRefl _)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_wordCount,subst_pairedData,subst_compactActionData,subst_records]
  exact (retained_summand _ _ _ _ _ _ _ hi).eqTrans (paired_at _ _ _ _ _ _ _).eqSymm

theorem direction_product_expansion (X Y G C m Q N S V r : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] fillingValue (assignment X Y G C m Q N) (slotFilling N S V r) r ≐
      qmul (factorProduct G C S V r) (retainedSum X Y m S V r) :=
  (column_det_product_subst X Y G C m Q N S V r layout).eqTrans
    (qmul_congr (.eqRefl _) (minor_prod_eq_sum _ _ _ _ _ _ fits))

#print axioms minor_prod_eq_sum
#print axioms direction_product_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
