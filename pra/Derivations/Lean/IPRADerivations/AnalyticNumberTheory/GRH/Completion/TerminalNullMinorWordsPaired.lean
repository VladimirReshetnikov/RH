import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsSides

/-! A finite pairing indexed by the common shape. Its two factors use
independent evaluations of the source matrices. -/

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

def pairedData (X Y m S V r : PTm n) :=
  pairT (pairT X Y) (pairT (pairT m S) (pairT V r))
ipra_subst pairedData

def pairedBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  qmul (leftValue (fstT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0))
    (rightValue (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0))

def retainedSum (X Y m S V r : PTm n) :=
  GaussianRationalFiniteSum.sum pairedBody (wordCount m V r) (pairedData X Y m S V r)
ipra_subst retainedSum [GaussianRationalFiniteSum.subst_sum]

theorem paired_at (X Y m S V r i : PTm n) :
    Γ ⊢[PRAAx] inst2 pairedBody i (pairedData X Y m S V r) ≐
      qmul (leftValue X m S V r i) (rightValue Y m S V r i) := by
  simp only [pairedBody,inst2,pairedData,subst_qmul,subst_leftValue,subst_rightValue,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT X Y) (pairT (pairT m S) (pairT V r))
  have b := snd_pair (Γ := Γ) (pairT X Y) (pairT (pairT m S) (pairT V r))
  refine qmul_congr ?_ ?_
  · ipra_congr (leftValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [a.fstE,b.fstE.fstE,b.fstE.sndE,b.sndE.fstE,b.sndE.sndE,.eqRefl i] using [subst_leftValue]
  · ipra_congr (rightValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [a.sndE,b.fstE.fstE,b.fstE.sndE,b.sndE.fstE,b.sndE.sndE,.eqRefl i] using [subst_rightValue]

#print axioms paired_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
