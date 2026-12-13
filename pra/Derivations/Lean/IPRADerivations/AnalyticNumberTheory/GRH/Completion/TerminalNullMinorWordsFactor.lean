import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsRecords

/-! Read one actual Cauchy–Binet product determinant on the compiled
table directly as a factor of the original product of minors. -/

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
open TerminalFillingProductAction (subst_columnProductMinor)
open private productMinorBody columnProductMinor column_product_read from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingProductAction

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem record_minor (X Y m S V r j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j r) (hm : Γ ⊢[PRAAx] le (sndT (entry V j)) m) :
    Γ ⊢[PRAAx] inst2 productMinorBody j (records X Y m S V r) ≐
      minorAt X Y m (entry S j) (entry V j) := by
  let s := entry S j
  let v := entry V j
  let I := initialRows (sndT v)
  simp only [inst2,productMinorBody,subst_columnProductMinor,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have read : Γ ⊢[PRAAx] columnProductMinor (entry (records X Y m S V r) j) ≐
      columnProductMinor (record X Y m (entry S j) (entry V j)) := by
    ipra_congr (columnProductMinor (var 0) : PTm 1) with [record_at X Y m S V r j hj]
      using [subst_columnProductMinor]
  exact read.eqTrans ((column_product_read (gathered X m s v) (entry Y s)
    I I m (sndT v)).eqTrans (prefix_minor (entry X s) (entry Y s) m v hm))

#print axioms record_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
