import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsLeft

/-! At a fixed retained ordinal the left factors depend only on X and
the right factors only on Y. Both read the same increasing list. -/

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

def leftPiece (X m S V r i j : PTm n) :=
  let v := entry V j
  let h := sndT v
  scalarDet (minorTable (gathered X m (entry S j) v) (initialRows h)
    (selectedRows m V r i j) m h) h
ipra_subst leftPiece

def rightPiece (Y m S V r i j : PTm n) :=
  let h := sndT (entry V j)
  scalarDet (minorTable (entry Y (entry S j)) (selectedRows m V r i j)
    (initialRows h) m h) h
ipra_subst rightPiece

theorem minor_congr {A B P R I J m k h l : PTm n}
    (a : Γ ⊢[PRAAx] A ≐ B) (p : Γ ⊢[PRAAx] P ≐ R) (q : Γ ⊢[PRAAx] I ≐ J)
    (u : Γ ⊢[PRAAx] m ≐ k) (v : Γ ⊢[PRAAx] h ≐ l) :
    Γ ⊢[PRAAx] scalarDet (minorTable A P I m h) h ≐ scalarDet (minorTable B R J k l) l := by
  ipra_congr (scalarDet (minorTable (var 0) (var 1) (var 2) (var 3) (var 4)) (var 4) : PTm 5)
    with [a,p,q,u,v] using [subst_minorTable,subst_scalarDet]

theorem left_piece_at (X Y m S V r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hj : Γ ⊢[PRAAx] lt j r) :
    let F := records X Y m S V r
    let p := choiceData (fillingRadix F r) (retainedFillingWord F r i) F
    Γ ⊢[PRAAx] inst2 (choiceBody leftFillingTerm) j p ≐ leftPiece X m S V r i j := by
  have e := shape_at X Y m S V r j hj
  refine (compact_left_minor_at _ _ _ _ (records_index X Y m S V r i hi) hj).eqTrans ?_
  exact minor_congr (field_at X Y m S V r j 0 hj) (field_at X Y m S V r j 2 hj)
    (rows_at X Y m S V r i j hi hj) e.fstE e.sndE

theorem right_piece_at (X Y m S V r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hj : Γ ⊢[PRAAx] lt j r) :
    let F := records X Y m S V r
    let p := choiceData (fillingRadix F r) (retainedFillingWord F r i) F
    Γ ⊢[PRAAx] inst2 (choiceBody rightFillingTerm) j p ≐ rightPiece Y m S V r i j := by
  have e := shape_at X Y m S V r j hj
  refine (compact_right_minor_at _ _ _ _ (records_index X Y m S V r i hi) hj).eqTrans ?_
  exact minor_congr (field_at X Y m S V r j 1 hj) (rows_at X Y m S V r i j hi hj)
    (field_at X Y m S V r j 3 hj) e.fstE e.sndE

#print axioms minor_congr
#print axioms left_piece_at
#print axioms right_piece_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
