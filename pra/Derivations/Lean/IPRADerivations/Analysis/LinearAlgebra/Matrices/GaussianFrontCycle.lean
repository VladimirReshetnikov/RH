import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Core.Chain

/-! # Moving the last coordinate to the front

The columns of this Gaussian permutation matrix are the standard basis
vectors in order m, 0, …, m−1. Right multiplication by it rotates the
columns of a rectangular matrix in that order. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.GaussianFrontCycle

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.Table (coordinate_of_table)
open GaussianIntegerCell (isIntCell_congr)
open GaussianIntegerCells (integerRect integerRow isIntCell_delta adjoint_at_integerRect)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table delta subst_delta delta_canonical table_scalar_shape)
open GaussianRationalHorner (qzero)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRowElimination (shape)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRightMapCode (coordinate_right_map)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId rightMap_id_right_at)
open SpreadMatrixTrace (same row same_iff_coordinates)
open SpreadOrthogonalProjector (adjoint gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r i j : PTm n}

def rowOf (m j : PTm n) := below zero j (pred j) m
def colOf (m i : PTm n) := below i m (succ i) zero

private def body : PTm 3 := delta (var 0) (rowOf (var 2) (var 1))
def matrix (m : PTm n) := table body (succ m) (succ m) m

ipra_subst [rowOf,colOf,matrix]

theorem rowOf_zero (m : PTm n) : Γ ⊢[PRAAx] rowOf m zero ≐ m :=
  of_le _ _ (le_refl _)

theorem rowOf_succ (m j : PTm n) : Γ ⊢[PRAAx] rowOf m (succ j) ≐ j :=
  (of_lt _ _ (Common.one_le_succ j)).eqTrans (pred_succ j)

theorem rowOf_lt (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] lt (rowOf m j) (succ m) := by
  ipra_cases zero_or_succ j as [z,s] with [hj]
  · ipra_rw [z,rowOf_zero] using [subst_rowOf]
    exact Order.lt_succ_of_le (le_refl _)
  · have e : _ ⊢[PRAAx] lt (pred j) m := le_congr s (.eqRefl _) (Order.le_of_lt_succ hj)
    ipra_rw [s,rowOf_succ] using [subst_rowOf]
    exact Order.lt_succ_of_le (le_of_lt e)

theorem colOf_rowOf (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] colOf m (rowOf m j) ≐ j := by
  ipra_cases zero_or_succ j as [z,s] with [hj]
  · ipra_rw [z,rowOf_zero] using [subst_colOf,subst_rowOf]
    exact of_le _ _ (le_refl _)
  · have e : _ ⊢[PRAAx] lt (pred j) m := le_congr s (.eqRefl _) (Order.le_of_lt_succ hj)
    ipra_rw [s,rowOf_succ] using [subst_colOf,subst_rowOf]
    exact of_lt _ _ e

theorem matrix_shape (m : PTm n) : Γ ⊢[PRAAx] shape (matrix m) (succ m) (succ m) :=
  table_scalar_shape _ _ _ _

theorem lookup (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (matrix m) i j ≐ delta i (rowOf m j) := by
  ipra_table hi hj [body,subst_delta,subst_rowOf]

theorem pivot (m : PTm n) : Γ ⊢[PRAAx] cell (matrix m) m zero ≐ qone :=
  (lookup (Order.lt_succ_of_le (le_refl _)) (Common.one_le_succ _)).eqTrans
    (delta_equal _ _ (rowOf_zero m).eqSymm)

theorem first_zero (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] cell (matrix m) i zero ≐ qzero := by
  ipra_rw [lookup (Order.lt_succ_of_le (le_of_lt hi)) (Common.one_le_succ m),rowOf_zero]
    using [subst_cell,subst_delta]
  exact delta_unequal _ _ (Common.ne_of_lt hi)

theorem interior (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix m) i (succ j) ≐ delta i j := by
  ipra_rw [lookup (Order.lt_succ_of_le (le_of_lt hi)) (Order.lt_succ_of_le hj),rowOf_succ]
    using [subst_cell,subst_delta]

theorem last_zero (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] cell (matrix m) m (succ j) ≐ qzero := by
  ipra_rw [lookup (Order.lt_succ_of_le (le_refl m)) (Order.lt_succ_of_le hj),rowOf_succ]
    using [subst_cell,subst_delta]
  exact delta_unequal _ _ (Order.ne_symm (Common.ne_of_lt hj))

theorem integer (m : PTm n) : Γ ⊢[PRAAx] integerRect (matrix m) (succ m) (succ m) := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_matrix,subst_cell]
  exact isIntCell_congr (lookup hi hj).eqSymm (isIntCell_delta _ _)

theorem mul_right (A : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (rightMap A (matrix m) r (succ m) (succ m)) i j ≐
      recode (cell A i (rowOf m j)) := by
  have hr := rowOf_lt hj
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((right_map_cell A (matId (succ m)) _ _ _ _ _ hi hr).eqSymm.eqTrans
      (rightMap_id_right_at _ _ _ _ _ hi hr)))
  ipra_qsum_congr [hk] with [hj,hr] using [scalarDot,subst_scalarData,subst_rowOf,subst_matrix,subst_matId]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (.eqRefl _)
    ((lookup hk hj).eqTrans (matId_at _ _ _ hk hr).eqSymm),← scalar_body_at _ _ _ _ _]

private theorem delta_rows (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] delta (rowOf m j) (rowOf m i) ≐ delta i j := by
  ipra_cases eq_or_ne i j as [e,ne] with [hi,hj]
  · ipra_rw [e] using [subst_delta,subst_rowOf]
    exact (delta_equal _ _ (.eqRefl _)).eqTrans (delta_equal _ _ (.eqRefl _)).eqSymm
  · refine (delta_unequal _ _ (.impI (ne.wk.impE ?_))).eqTrans (delta_unequal _ _ ne).eqSymm
    exact ipra_chain [← colOf_rowOf hi.wk,of_col m Prf.hyp0.eqSymm,colOf_rowOf hj.wk]
where
  of_col {n : ℕ} {Γ : List (Fm PTm n)} {u v : PTm n} (m : PTm n) (e : Γ ⊢[PRAAx] u ≐ v) :
      Γ ⊢[PRAAx] colOf m u ≐ colOf m v := by ipra_rw [e] using [subst_colOf]

theorem gram_at (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (gram (matrix m) (succ m) (succ m)) i j ≐ delta i j := by
  have read := (adjoint_at_integerRect (integer m) (rowOf_lt hj) hi).eqTrans (lookup (rowOf_lt hj) hi)
  exact (mul_right (adjoint (matrix m) (succ m) (succ m)) hi hj).eqTrans
    ((recode_congr read).eqTrans ((recode_eq _ (delta_canonical _ _)).eqTrans (delta_rows hi hj)))

theorem gram_matrix (m : PTm n) :
    Γ ⊢[PRAAx] gram (matrix m) (succ m) (succ m) ≐ matId (succ m) := by
  have h : Γ ⊢[PRAAx] same (gram (matrix m) (succ m) (succ m)) (matId (succ m)) (succ m) (succ m) := by
    unfold same row
    ipra_enter [hi,hj] using [subst_gram,subst_matrix,subst_matId,subst_cell]
    exact (gram_at hi hj).eqTrans (matId_at _ _ _ hi hj).eqSymm
  exact (coordinate_right_map (adjoint (matrix m) (succ m) (succ m)) (matrix m)
    (succ m) (succ m) (succ m)).eqSymm.eqTrans
    (((same_iff_coordinates _ _ _ _).iffMpr h).eqTrans (coordinate_of_table _ _ _ _))

#print axioms subst_rowOf
#print axioms subst_colOf
#print axioms subst_matrix
#print axioms rowOf_zero
#print axioms rowOf_succ
#print axioms rowOf_lt
#print axioms colOf_rowOf
#print axioms matrix_shape
#print axioms lookup
#print axioms pivot
#print axioms first_zero
#print axioms interior
#print axioms last_zero
#print axioms integer
#print axioms mul_right
#print axioms delta_rows
#print axioms gram_at
#print axioms gram_matrix

end LeanProofs.IPRA.Analysis.GaussianFrontCycle
