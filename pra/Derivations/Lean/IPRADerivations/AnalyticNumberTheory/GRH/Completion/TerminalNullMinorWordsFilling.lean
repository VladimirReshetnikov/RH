import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsSelect

/-! One retained word gives two fillings of the original height profile. -/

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

def wordColumn (right : Bool) (N m S V r i j : PTm n) :=
  let v := entry V j
  let h := sndT v
  let I := selectedRows m V r i j
  let s := entry S j
  pairT (if right then labels m m s I (initialRows h) h else labels N m s (fstT v) I h) h

theorem subst_wordColumn {n' : ℕ} (σ : Fin n → PTm n') (right : Bool) (N m S V r i j : PTm n) :
    Syn.subst σ (wordColumn right N m S V r i j) =
      wordColumn right (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ S) (Syn.subst σ V)
        (Syn.subst σ r) (Syn.subst σ i) (Syn.subst σ j) := by
  cases right <;> simp only [wordColumn, Bool.false_eq_true, if_false, if_true, subst_pairT,
    subst_labels, subst_initialRows, subst_selectedRows, subst_fstT, subst_sndT, subst_entry]

def wordFillingBody (right : Bool) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  wordColumn right (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)

def wordFilling (right : Bool) (N m S V r i : PTm n) :=
  sequence (wordFillingBody right) r (pairT (pairT N m) (pairT (pairT S V) (pairT r i)))
ipra_subst wordFilling

theorem word_column (right : Bool) (N m S V r i j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (wordFilling right N m S V r i) j ≐ wordColumn right N m S V r i j := by
  refine (sequence_decode (wordFillingBody right) hj).eqTrans ?_
  simp only [inst2,wordFillingBody,subst_wordColumn,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT N m) (pairT (pairT S V) (pairT r i))
  have b := snd_pair (Γ := Γ) (pairT N m) (pairT (pairT S V) (pairT r i))
  ipra_congr (wordColumn right (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [a.fstE,a.sndE,b.fstE.fstE,b.fstE.sndE,b.sndE.fstE,b.sndE.sndE,.eqRefl j]
    using [subst_wordColumn]

#print axioms subst_wordColumn
#print axioms word_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
