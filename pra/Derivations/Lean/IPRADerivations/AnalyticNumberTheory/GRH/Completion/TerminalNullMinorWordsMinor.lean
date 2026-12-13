import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsPrefix

/-! After gathering the desired rows in order, a prefix minor of the
square action is exactly the original rectangular minor. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixMatrix (A B m V : PTm n) :=
  let h := sndT V
  minorTable (rightMap (rowSelectionTable A (fstT V) h m) B m m m)
    (initialRows h) (initialRows h) m h
ipra_subst prefixMatrix

theorem prefix_cell (A B m V i j : PTm n)
    (hm : Γ ⊢[PRAAx] le (sndT V) m)
    (hi : Γ ⊢[PRAAx] lt i (sndT V)) (hj : Γ ⊢[PRAAx] lt j (sndT V)) :
    Γ ⊢[PRAAx] cell (prefixMatrix A B m V) i j ≐ cell (minorMatrix A B m V) i j := by
  let h := sndT V
  let X := rowSelectionTable A (fstT V) h m
  let I := initialRows h
  have ii := TerminalFillingMinorAction.selection_in_at (initial_in _ _ hm) hi
  have jj := TerminalFillingMinorAction.selection_in_at (initial_in _ _ hm) hj
  refine (minor_at (rightMap X B m m m) I I m h i j hi hj ii).eqTrans ?_
  refine (recode_congr (right_map_cell X B m m m _ _ ii jj)).eqTrans ?_
  refine (recode_eq _ (scalar_dot_canonical _ _ _ _ _)).eqTrans ?_
  refine (scalar_dot_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (initial_at _ _ hi) (initial_at _ _ hj)).eqTrans ?_
  exact (selected_dot _ _ _ _ _ _ _ hi).eqTrans (minor_cell _ _ _ _ _ _ hi hj).eqSymm

theorem prefix_minor (A B m V : PTm n) (hm : Γ ⊢[PRAAx] le (sndT V) m) :
    Γ ⊢[PRAAx] scalarDet (prefixMatrix A B m V) (sndT V) ≐
      scalarDet (minorMatrix A B m V) (sndT V) := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [hm] using [subst_prefixMatrix,subst_minorMatrix]
  exact value_equal_of_code (prefix_cell _ _ _ _ _ _ hm hi hj)

#print axioms prefix_cell
#print axioms prefix_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
