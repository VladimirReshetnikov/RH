import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsShape

/-! Decode all increasing intermediate selections from just the
column heights, the common dimension and one retained ordinal. -/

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

def wordCount (m V r : PTm n) := retainedFillingCount (shape m V r) r
ipra_subst wordCount

def selectedRows (m V r i j : PTm n) :=
  let F := shape m V r
  let u := digit (fillingRadix F r) (retainedFillingWord F r i) j
  digitRows m (sndT (entry V j)) u
ipra_subst selectedRows

theorem count_records (X Y m S V r : PTm n) :
    Γ ⊢[PRAAx] retainedFillingCount (records X Y m S V r) r ≐ wordCount m V r :=
  retained_count_of_shape _ _ _ (records_shape _ _ _ _ _ _)

theorem records_index (X Y m S V r i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] lt i (retainedFillingCount (records X Y m S V r) r) :=
  lt_congr (.eqRefl _) (count_records X Y m S V r).eqSymm hi

theorem rows_at (X Y m S V r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hj : Γ ⊢[PRAAx] lt j r) :
    let F := records X Y m S V r
    let c := entry F j
    let u := digit (fillingRadix F r) (retainedFillingWord F r i) j
    Γ ⊢[PRAAx] digitRows (dimension c) (height c) u ≐ selectedRows m V r i j := by
  intro F c u
  have e := shape_at X Y m S V r j hj
  have same := records_shape (Γ := Γ) X Y m S V r
  have rad := filling_radix_of_shape _ _ _ same
  have w := retained_word_of_shape _ _ _ _ same (records_index _ _ _ _ _ _ _ hi)
  unfold selectedRows dimension height
  dsimp only [u,c,F]
  ipra_congr (digitRows (var 0) (var 1) (digit (var 2) (var 3) (var 4)) : PTm 5)
    with [e.fstE,e.sndE,rad,w,.eqRefl j] using [subst_digitRows,subst_digit]

theorem rows_in (m V r i j : PTm n) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] selectionIn (selectedRows m V r i j) (sndT (entry V j)) m := by
  have e := shape_at zero zero m zero V r j hj
  have rows := rows_at zero zero m zero V r i j hi hj
  exact selection_transport rows.eqSymm e.sndE.eqSymm e.fstE.eqSymm
    (compact_rows_in_range (shape m V r) r i j (valid_records _ _ _ _ _ _ fits) hj)

#print axioms count_records
#print axioms records_index
#print axioms rows_at
#print axioms rows_in

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
