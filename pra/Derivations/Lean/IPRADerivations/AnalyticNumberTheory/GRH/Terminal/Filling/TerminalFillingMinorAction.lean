import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowCauchyBinet
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-!
# The finite column-minor action used by tensor fillings

Select rows and columns of the literal matrix product. The selected
determinant is the Cauchy–Binet sum for that column. Row and column
indices in a filling are the actual entries of its coded sequences.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMinorAction

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant
  (scalarDet subst_scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant
  (rectangularProduct subst_rectangularProduct rectangular_product_lookup selectedColumns subst_selectedColumns selected_columns_lookup orderedData)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr recode_canonical recode_eq)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (value_equal_of_code equal_values_of_recode_equal)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (dg_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalRowMinor (rowMinor subst_rowMinor row_minor_at rowSelectionTable subst_rowSelectionTable row_selection_at)
open TerminalRowCauchyBinet (groupedSum groupedBody grouped_body_kept rectangular_cauchy_binet_all)
open TerminalRowIncreasing (increasingWordBit)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def columnBody : PTm 3 :=
  cell (fstT (var 2)) (var 0) (entry (sndT (var 2)) (var 1))

/-- Keep the indicated columns, retaining the first `b` original rows. -/
def columnSelectionTable (A Q b h : PTm n) : PTm n :=
  table columnBody b h (pairT A Q)

ipra_subst columnSelectionTable [subst_table, subst_pairT]

theorem column_at (A Q b h i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (columnSelectionTable A Q b h) i j ≐ cell A i (entry Q j) := by
  refine (table_lookup columnBody b h (pairT A Q) i j hi hj).eqTrans ?_
  simp only [columnBody, subst_cell, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact cell_congr (fst_pair _ _) (.eqRefl _) (entry_congr (snd_pair _ _) (.eqRefl _))

/-- The numerical row and column selections of one square filling minor. -/
def minorTable (A P Q b h : PTm n) : PTm n :=
  rowMinor (columnSelectionTable A Q b h) P h

ipra_subst minorTable [subst_rowMinor, subst_columnSelectionTable]

/-- All selected indices lie in the original table. -/
def selectionIn (P h b : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ lt (entry (Syn.shift P) (var 0)) (Syn.shift b))

ipra_subst selectionIn [subst_entry, subst_lt, Syn.subst_shift, Syn.shift_subst]

theorem selection_in_at {P h b i : PTm n} (hP : Γ ⊢[PRAAx] selectionIn P h b)
    (hi : Γ ⊢[PRAAx] lt i h) : Γ ⊢[PRAAx] lt (entry P i) b :=
  .impE (by simpa using hP.allE i) hi

theorem minor_at (A P Q b h i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (hpi : Γ ⊢[PRAAx] lt (entry P i) b) :
    Γ ⊢[PRAAx] cell (minorTable A P Q b h) i j ≐ recode (cell A (entry P i) (entry Q j)) :=
  (row_minor_at (columnSelectionTable A Q b h) P hi hj).eqTrans
    (recode_congr (column_at A Q b h (entry P i) j hpi hj))

private theorem selected_dot (A B P Q b h i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] scalarDot (rowSelectionTable A P h b) (columnSelectionTable B Q b h) b i j ≐
      scalarDot A B b (entry P i) (entry Q j) := by
  have his := hi.shift; have hjs := hj.shift
  change Γ ⊢[PRAAx] LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum scalarBody b _ ≐
    LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum scalarBody b _
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp [Fm.shift, Syn.shift] at his hjs ⊢
  exact (scalar_body_at _ _ _ _ (var 0)).eqTrans
    ((qmul_congr (row_selection_at _ _ his.wk Prf.hyp0) (column_at _ _ _ _ (var 0) _ Prf.hyp0 hjs.wk)).eqTrans
      ((qmul_recode_left _ _).eqTrans (scalar_body_at _ _ _ _ (var 0)).eqSymm))

/-- The actual minor of the action product is its sum over the intermediate increasing selections. -/
theorem minor_product (A B P Q b h : PTm n)
    (hP : Γ ⊢[PRAAx] selectionIn P h b) (hQ : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] scalarDet (minorTable (rightMap A B b b b) P Q b h) h ≐
      groupedSum (rowSelectionTable A P h b) (columnSelectionTable B Q b h) b h := by
  have ps := hP.shift.shift; have qs := hQ.shift.shift
  refine (scalar_det_congr _ _ h (.allI (.impI (.allI (.impI ?_))))).eqTrans
    (rectangular_cauchy_binet_all (rowSelectionTable A P h b) (columnSelectionTable B Q b h) b h)
  simp [Fm.shift, Syn.shift] at ps qs ⊢
  exact equal_values_of_recode_equal _ _
    ((recode_congr (((minor_at (rightMap _ _ _ _ _) _ _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0
        (selection_in_at ps.wk.wk Prf.hyp1)).eqTrans
      (recode_congr (right_map_cell _ _ _ _ _ (entry _ (var 1)) (entry _ (var 0))
        (selection_in_at ps.wk.wk Prf.hyp1) (selection_in_at qs.wk.wk Prf.hyp0)))).eqTrans
      (recode_congr ((rectangular_product_lookup (rowSelectionTable _ _ _ _)
        (columnSelectionTable _ _ _ _) _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
        (selected_dot _ _ _ _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0))).eqSymm)).eqTrans
      (recode_eq _ (recode_canonical _)))

private theorem selected_column_minor (A P b h u : PTm n)
    (hP : Γ ⊢[PRAAx] selectionIn P h b) :
    Γ ⊢[PRAAx] scalarDet (selectedColumns (rowSelectionTable A P h b) b h u) h ≐
      scalarDet (minorTable A P (digitRows b h u) b h) h := by
  have ps := hP.shift.shift
  refine scalar_det_congr _ _ h (.allI (.impI (.allI (.impI ?_))))
  simp [Fm.shift, Syn.shift] at ps ⊢
  exact value_equal_of_code
    (((selected_columns_lookup (rowSelectionTable _ _ _ _) _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (row_selection_at _ _ Prf.hyp1
        (dg_lt (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) (selection_in_at ps.wk.wk Prf.hyp1)))
          (var 0) (Syn.shift (Syn.shift u))))).eqTrans
      ((minor_at _ _ (digitRows _ _ _) _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0
        (selection_in_at ps.wk.wk Prf.hyp1)).eqTrans
        (recode_congr (cell_congr (.eqRefl _) (.eqRefl _) (digit_rows_at _ _ Prf.hyp0)))).eqSymm)

/-- The summand of an increasing intermediate selection is the product of its two actual filling minors. -/
theorem minor_product_summand (A B P Q b h u : PTm n)
    (hP : Γ ⊢[PRAAx] selectionIn P h b)
    (inc : Γ ⊢[PRAAx] increasingWordBit b h u ≐ one) :
    let I := digitRows b h u
    Γ ⊢[PRAAx] inst2 groupedBody u (orderedData (rowSelectionTable A P h b) (columnSelectionTable B Q b h) b h) ≐
      qmul (scalarDet (minorTable A P I b h) h) (scalarDet (minorTable B I Q b h) h) :=
  (grouped_body_kept (rowSelectionTable A P h b) (columnSelectionTable B Q b h) b h u inc).eqTrans
    (qmul_congr (selected_column_minor A P b h u hP) (.eqRefl _))

theorem minor_product_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (selectionIn (var 2) (var 5) (var 4) ⟶ selectionIn (var 3) (var 5) (var 4) ⟶
      scalarDet (minorTable (rightMap (var 0) (var 1) (var 4) (var 4) (var 4))
        (var 2) (var 3) (var 4) (var 5)) (var 5) ≐
      groupedSum (rowSelectionTable (var 0) (var 2) (var 5) (var 4))
        (columnSelectionTable (var 1) (var 3) (var 4) (var 5)) (var 4) (var 5)) :=
  closeUniv 6 (.impI (.impI (minor_product _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMinorAction
