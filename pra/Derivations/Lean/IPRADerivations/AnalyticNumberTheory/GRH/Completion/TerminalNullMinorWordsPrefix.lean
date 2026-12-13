import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingProductAction

/-! For a rectangular left matrix first gather the selected target
rows. Both minor index lists can then be the initial segment. -/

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

def initialRows (h : PTm n) := sequence (var 0) h zero
ipra_subst initialRows

theorem initial_at (h i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (initialRows h) i ≐ i := by
  refine (sequence_decode (var 0) hi).eqTrans ?_
  exact .eqRefl _

theorem initial_in (h m : PTm n) (hm : Γ ⊢[PRAAx] le h m) :
    Γ ⊢[PRAAx] selectionIn (initialRows h) h m := by
  unfold selectionIn
  ipra_enter [hi] with [hm] using [subst_initialRows]
  exact lt_congr (initial_at _ _ hi).eqSymm (.eqRefl _) (lt_of_lt_of_le hi hm)

theorem selected_dot (A B P h m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] scalarDot (rowSelectionTable A P h m) B m i j ≐
      scalarDot A B m (entry P i) j := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] with [hi] using [subst_scalarData,subst_rowSelectionTable,subst_entry]
  refine (scalar_body_at _ _ _ _ _).eqTrans ?_
  exact (qmul_congr (row_selection_at _ _ hi ha) (.eqRefl _)).eqTrans
    ((qmul_recode_left _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms initial_at
#print axioms initial_in
#print axioms selected_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
