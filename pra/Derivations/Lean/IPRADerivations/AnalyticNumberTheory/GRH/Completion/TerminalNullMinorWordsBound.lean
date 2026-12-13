import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsFilling

/-! Transport the grid bound across a compiled column record. -/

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

theorem record_label_lt (Q N m s F j P I h a k : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hp : Γ ⊢[PRAAx] selectionIn P h N) (hi : Γ ⊢[PRAAx] selectionIn I h m)
    (e : Γ ⊢[PRAAx] entry F j ≐ pairT (labels N m s P I h) h)
    (ha : Γ ⊢[PRAAx] lt a (sndT (entry F j))) (hk : Γ ⊢[PRAAx] lt k (sndT (entry F j))) :
    Γ ⊢[PRAAx] lt (cell (fstT (entry F j)) a k) (volume Q N m) := by
  have cellEq := entry_congr (entry_congr e.fstE (.eqRefl a)) (.eqRefl k)
  exact lt_congr cellEq.eqSymm (.eqRefl _) (label_lt _ _ _ _ _ _ _ _ _ hs hp hi
    (lt_congr (.eqRefl _) e.sndE ha) (lt_congr (.eqRefl _) e.sndE hk))

theorem word_height (right : Bool) (N m S V r i j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] sndT (entry (wordFilling right N m S V r i) j) ≐ sndT (entry V j) :=
  (congrSnd (word_column right N m S V r i j hj)).eqTrans (snd_pair _ _)

#print axioms record_label_lt
#print axioms word_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
