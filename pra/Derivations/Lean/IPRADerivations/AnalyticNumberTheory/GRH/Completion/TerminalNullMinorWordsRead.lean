import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsSelect

/-! Read the two selected minors on common, independently chosen assignments. -/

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

theorem left_cell (x Q N m s P I h a k : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hp : Γ ⊢[PRAAx] selectionIn P h N) (hi : Γ ⊢[PRAAx] selectionIn I h m)
    (hm : Γ ⊢[PRAAx] le h m) (ha : Γ ⊢[PRAAx] lt a h) (hk : Γ ⊢[PRAAx] lt k h) :
    let A := rowSelectionTable (entry (sites x Q N m) s) P h m
    Γ ⊢[PRAAx] valueEqual (cell (minorTable A (initialRows h) I m h) a k)
      (cell (evaluation x (labels N m s P I h) h) a k) := by
  intro A
  have init := initial_at h a ha
  refine values_of_recode ((minor_at _ _ _ _ _ _ _ ha hk
    (selection_in_at (initial_in h m hm) ha)).eqTrans ?_)
  refine Prf.eqTrans (recode_congr ?_) (recode_eq _ (recode_canonical _))
  refine (entry_congr (entry_congr (.eqRefl A) init) (.eqRefl _)).eqTrans ?_
  refine (row_selection_at _ _ ha (selection_in_at hi hk)).eqTrans ?_
  exact recode_congr (labels_cell x Q N m s P I h a k hs hp hi ha hk)

theorem right_det (x Q m s I h : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hi : Γ ⊢[PRAAx] selectionIn I h m) (hm : Γ ⊢[PRAAx] le h m) :
    Γ ⊢[PRAAx] scalarDet (minorTable (entry (sites x Q m m) s) I (initialRows h) m h) h ≐
      scalarDet (evaluation x (labels m m s I (initialRows h) h) h) h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [ha,hk] with [hs,hi,hm] using [subst_selectionIn,subst_initialRows,subst_sites,
    subst_entry,subst_minorTable,subst_evaluation,subst_labels]
  exact values_of_recode ((minor_at _ _ _ _ _ _ _ ha hk (selection_in_at hi ha)).eqTrans
    (recode_congr (labels_cell _ _ _ _ _ _ _ _ _ _ hs hi (initial_in _ _ hm) ha hk)))

theorem left_det (x Q N m s P I h : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hp : Γ ⊢[PRAAx] selectionIn P h N) (hi : Γ ⊢[PRAAx] selectionIn I h m)
    (hm : Γ ⊢[PRAAx] le h m) :
    let A := rowSelectionTable (entry (sites x Q N m) s) P h m
    Γ ⊢[PRAAx] scalarDet (minorTable A (initialRows h) I m h) h ≐
      scalarDet (evaluation x (labels N m s P I h) h) h := by
  dsimp only
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [ha,hk] with [hs,hp,hi,hm] using [subst_selectionIn,subst_initialRows,subst_sites,
    subst_entry,subst_minorTable,subst_evaluation,subst_labels,subst_rowSelectionTable]
  exact left_cell _ _ _ _ _ _ _ _ _ _ hs hp hi hm ha hk

#print axioms left_cell
#print axioms right_det
#print axioms left_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
