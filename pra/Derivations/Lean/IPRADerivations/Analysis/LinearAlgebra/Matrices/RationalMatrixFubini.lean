import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini

/-! # Interchanging two finite sums of rational matrices

Fixing a matrix entry turns the two nested matrix sums into the row
and column folds of a single rational array. Both index ranges and
the matrix dimension may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMatrixAlgebra (matEq matEqRow cell_congr)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_at)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowTotals (T : PTm 3) : PTm 2 :=
  matSum (rowBody T) (fstT (var 1)) (pairT (var 0) (sndT (sndT (var 1)))) (fstT (sndT (var 1)))

def columnTotals (T : PTm 3) : PTm 2 :=
  matSum (columnBody T) (fstT (var 1)) (pairT (var 0) (sndT (sndT (var 1)))) (fstT (sndT (var 1)))

theorem rowTotals_at (T : PTm 3) (i J s x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowTotals T) i (pairT J (pairT s x)) ≐ matSum (rowBody T) J (pairT i x) s := by
  ipra_eval [rowTotals,subst_matSum]

theorem columnTotals_at (T : PTm 3) (j I s x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnTotals T) j (pairT I (pairT s x)) ≐ matSum (columnBody T) I (pairT j x) s := by
  ipra_eval [columnTotals,subst_matSum]

private def entries (T : PTm 3) : PTm 3 :=
  let rc := sndT (var 2)
  cell (inst3 T (var 0) (var 1) (fstT (var 2))) (fstT rc) (sndT rc)

private theorem entries_at (T : PTm 3) (i j x r c : PTm n) :
    Γ ⊢[PRAAx] inst3 (entries T) i j (pairT x (pairT r c)) ≐ cell (inst3 T i j x) r c := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT x (pairT r c)] (entries T) ≐ _
  simp only [entries,subst_cell,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [subst_cell,subst_inst3]

variable {s r c : PTm n}

private theorem read_rows (T : PTm 3) (I J x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r s) (hc : Γ ⊢[PRAAx] lt c s) :
    Γ ⊢[PRAAx] cell (matSum (rowTotals T) I (pairT J (pairT s x)) s) r c ≐
      rowFirst (entries T) I J (pairT x (pairT r c)) := by
  refine (matSum_at _ _ _ _ _ _ hr hc).eqTrans ?_
  unfold rowFirst
  apply sum_ext
  unfold termwiseEq
  ipra_enter [_hi] with [hr,hc] using [subst_rationalEq,subst_term]
  apply rationalEq_of_eq
  refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
  refine (cell_congr (rowTotals_at _ _ _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  refine (matSum_at _ _ _ _ _ _ hr hc).eqTrans (Prf.eqTrans ?_ (row_sum_at _ _ _ _).eqSymm)
  unfold RationalFiniteFubini.row
  apply sum_ext
  unfold termwiseEq
  ipra_enter [_hj] using [subst_rationalEq,subst_term]
  apply rationalEq_of_eq
  refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
  refine (cell_congr (row_entry _ _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  exact (entries_at _ _ _ _ _ _).eqSymm.eqTrans (row_entry _ _ _ _).eqSymm

private theorem read_columns (T : PTm 3) (I J x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r s) (hc : Γ ⊢[PRAAx] lt c s) :
    Γ ⊢[PRAAx] cell (matSum (columnTotals T) J (pairT I (pairT s x)) s) r c ≐
      columnFirst (entries T) I J (pairT x (pairT r c)) := by
  refine (matSum_at _ _ _ _ _ _ hr hc).eqTrans ?_
  unfold columnFirst
  apply sum_ext
  unfold termwiseEq
  ipra_enter [_hj] with [hr,hc] using [subst_rationalEq,subst_term]
  apply rationalEq_of_eq
  refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
  refine (cell_congr (columnTotals_at _ _ _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  refine (matSum_at _ _ _ _ _ _ hr hc).eqTrans (Prf.eqTrans ?_ (column_sum_at _ _ _ _).eqSymm)
  unfold RationalFiniteFubini.column
  apply sum_ext
  unfold termwiseEq
  ipra_enter [_hi] using [subst_rationalEq,subst_term]
  apply rationalEq_of_eq
  refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
  refine (cell_congr (column_entry _ _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  exact (entries_at _ _ _ _ _ _).eqSymm.eqTrans (column_entry _ _ _ _).eqSymm

theorem matrix_fubini (T : PTm 3) (I J s x : PTm n) :
    Γ ⊢[PRAAx] matEq (matSum (rowTotals T) I (pairT J (pairT s x)) s)
      (matSum (columnTotals T) J (pairT I (pairT s x)) s) s s := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] using [subst_rationalEq,subst_cell,subst_matSum]
  apply rationalEq_of_eq
  refine (read_rows T _ _ _ hr hc).eqTrans ?_
  exact (RationalFiniteFubini.fubini _ _ _ _).eqTrans (read_columns T _ _ _ hr hc).eqSymm

#print axioms matrix_fubini

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
