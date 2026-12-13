import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsGrid

/-! Select the raw variable labels of a minor before evaluating at any assignment. -/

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

def labels (N m s P I h : PTm n) := selectLabels (grid N m s) P I h
ipra_subst labels

theorem label_at (N m s P I h a k : PTm n) (hp : Γ ⊢[PRAAx] selectionIn P h N)
    (hi : Γ ⊢[PRAAx] selectionIn I h m) (ha : Γ ⊢[PRAAx] lt a h)
    (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] cell (labels N m s P I h) a k ≐ address N m s (entry P a) (entry I k) :=
  (selected_label_at _ _ _ _ _ _ ha hk).eqTrans
    (grid_at _ _ _ _ _ (selection_in_at hp ha) (selection_in_at hi hk))

theorem label_lt (Q N m s P I h a k : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hp : Γ ⊢[PRAAx] selectionIn P h N) (hi : Γ ⊢[PRAAx] selectionIn I h m)
    (ha : Γ ⊢[PRAAx] lt a h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] lt (cell (labels N m s P I h) a k) (volume Q N m) :=
  lt_congr (label_at _ _ _ _ _ _ _ _ hp hi ha hk).eqSymm (.eqRefl _)
    (address_lt _ _ _ _ _ _ hs (selection_in_at hp ha) (selection_in_at hi hk))

theorem labels_cell (x Q N m s P I h a k : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hp : Γ ⊢[PRAAx] selectionIn P h N) (hi : Γ ⊢[PRAAx] selectionIn I h m)
    (ha : Γ ⊢[PRAAx] lt a h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] cell (entry (sites x Q N m) s) (entry P a) (entry I k) ≐
      cell (evaluation x (labels N m s P I h) h) a k :=
  (sites_cell x Q N m s _ _ hs (selection_in_at hp ha) (selection_in_at hi hk)).eqTrans
    ((evaluation_at _ _ _ _ _ ha hk).eqTrans
      (entry_congr (.eqRefl _) (label_at _ _ _ _ _ _ _ _ hp hi ha hk))).eqSymm

theorem values_of_recode {q t : PTm n} (e : Γ ⊢[PRAAx] q ≐ recode t) :
    Γ ⊢[PRAAx] valueEqual q t :=
  equal_values_of_recode_equal _ _ ((recode_congr e).eqTrans (recode_eq _ (recode_canonical _)))

#print axioms label_at
#print axioms label_lt
#print axioms labels_cell
#print axioms values_of_recode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
