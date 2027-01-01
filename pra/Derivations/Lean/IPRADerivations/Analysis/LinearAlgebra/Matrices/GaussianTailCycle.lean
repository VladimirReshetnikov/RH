import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFrontCycle
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeCompletionElimination
import IPRADerivations.Core.OffsetOrder

/-! # Cycling the coordinates after the first

Column 0 is fixed. The other columns have their unit entries in rows
2, …, m, 1. Thus the lower block is the transpose of the permutation
that moves the last coordinate to the front. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.GaussianTailCycle

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.Table (coordinate_of_table)
open GaussianIntegerCell (isIntCell_congr)
open GaussianIntegerCells (integerCells integerRow isIntCell_delta adjoint_at_integerRect)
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
open GaussianVandermondeCompletionElimination (delta_congr)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId rightMap_id_right_at)
open SpreadMatrixTrace (same row same_iff_coordinates)
open SpreadOrthogonalProjector (adjoint gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r i j : PTm n}

def rowOf (m j : PTm n) := below zero j (succ (below j m j zero)) zero
def colOf (m i : PTm n) := below zero i (below one i (pred i) m) zero

private def body : PTm 3 := delta (var 0) (rowOf (var 2) (var 1))
def matrix (m : PTm n) := table body (succ m) (succ m) m

ipra_subst [rowOf,colOf,matrix]

theorem rowOf_zero (m : PTm n) : Γ ⊢[PRAAx] rowOf m zero ≐ zero :=
  of_le _ _ (le_refl _)

theorem rowOf_step (pos : Γ ⊢[PRAAx] le one j) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rowOf m j ≐ succ j :=
  (of_lt _ _ pos).eqTrans (congrSucc (of_lt _ _ hj))

theorem rowOf_last (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx] rowOf m m ≐ one :=
  (of_lt _ _ hm).eqTrans (congrSucc (of_le _ _ (le_refl m)))

theorem rowOf_lt (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] lt (rowOf m j) (succ m) := by
  ipra_cases lt_or_eq_of_le (zero_le j) as [pos,z] with [hj]
  · ipra_cases Order.lt_succ_cases hj as [before,last] with [pos]
    · exact lt_congr (rowOf_step pos before).eqSymm (.eqRefl _) (Order.succ_le_succ before)
    · ipra_rw [last] at pos
      ipra_rw [last,rowOf_last pos] using [subst_rowOf]
      exact Order.lt_succ_of_le pos
  · ipra_rw [← z,rowOf_zero] using [subst_rowOf]
    exact Common.one_le_succ _

theorem colOf_rowOf (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] colOf m (rowOf m j) ≐ j := by
  ipra_cases lt_or_eq_of_le (zero_le j) as [pos,z] with [hj]
  · ipra_cases Order.lt_succ_cases hj as [before,last] with [pos]
    · ipra_rw [rowOf_step pos before] using [subst_colOf]
      exact ipra_chain [of_lt _ _ (Common.one_le_succ j),of_lt _ _ (Order.succ_le_succ pos),pred_succ j]
    · ipra_rw [last] at pos
      ipra_rw [last,rowOf_last pos] using [subst_colOf,subst_rowOf]
      exact (of_lt _ _ (le_refl one)).eqTrans (of_le _ _ (le_refl one))
  · ipra_rw [← z,rowOf_zero] using [subst_colOf,subst_rowOf]
    exact of_le _ _ (le_refl zero)

theorem matrix_shape (m : PTm n) : Γ ⊢[PRAAx] shape (matrix m) (succ m) (succ m) :=
  table_scalar_shape _ _ _ _

theorem lookup (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (matrix m) i j ≐ delta i (rowOf m j) := by
  ipra_table hi hj [body,subst_delta,subst_rowOf]

theorem pivot (m : PTm n) : Γ ⊢[PRAAx] cell (matrix m) zero zero ≐ qone :=
  (lookup (Common.one_le_succ m) (Common.one_le_succ m)).eqTrans (delta_equal _ _ (rowOf_zero m).eqSymm)

theorem first_zero (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (matrix m) (succ i) zero ≐ qzero :=
  ipra_chain [lookup (Order.succ_le_succ hi) (Common.one_le_succ m),
    delta_congr (.eqRefl _) (rowOf_zero m),delta_unequal _ _ (PRA.succNeZero _)]

theorem top_zero (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix m) zero (succ j) ≐ qzero :=
  ipra_chain [lookup (Common.one_le_succ m) (Order.succ_le_succ hj),
    delta_congr (.eqRefl _) (of_lt _ _ (Common.one_le_succ j)),
    delta_unequal _ _ (Order.ne_symm (PRA.succNeZero _))]

theorem last_one (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] cell (matrix m) one m ≐ qone :=
  (lookup (Order.lt_succ_of_le hm) (le_refl (succ m))).eqTrans (delta_equal _ _ (rowOf_last hm).eqSymm)

theorem last_zero (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (ne : Γ ⊢[PRAAx] neg (i ≐ one)) : Γ ⊢[PRAAx] cell (matrix m) i m ≐ qzero :=
  ipra_chain [lookup hi (le_refl (succ m)),delta_congr (.eqRefl _) (rowOf_last hm),delta_unequal _ _ ne]

theorem delta_succ (i j : PTm n) : Γ ⊢[PRAAx] delta (succ i) (succ j) ≐ delta i j := by
  ipra_cases eq_or_ne i j as [e,ne]
  · exact (delta_equal _ _ (congrSucc e)).eqTrans (delta_equal _ _ e).eqSymm
  · exact (delta_unequal _ _ (.impI (ne.wk.impE (succ_inj Prf.hyp0)))).eqTrans
      (delta_unequal _ _ ne).eqSymm

theorem step (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] cell (matrix m) (succ i) (succ j) ≐ delta i (succ j) :=
  ipra_chain [lookup (Order.succ_le_succ hi) (Order.succ_le_succ (le_of_lt hj)),
    delta_congr (.eqRefl _) (rowOf_step (Common.one_le_succ j) hj),delta_succ _ _]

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

private theorem front_inverse (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] rowOf (succ m) (succ (GaussianFrontCycle.rowOf m i)) ≐ succ i := by
  ipra_cases zero_or_succ i as [z,s] with [hi]
  · ipra_rw [z,GaussianFrontCycle.rowOf_zero] using [subst_rowOf,GaussianFrontCycle.subst_rowOf]
    exact rowOf_last (Common.one_le_succ _)
  · have b := le_congr s (.eqRefl _) (Order.le_of_lt_succ hi)
    ipra_rw [s,GaussianFrontCycle.rowOf_succ] using [subst_rowOf,GaussianFrontCycle.subst_rowOf]
    exact rowOf_step (Common.one_le_succ _) (Order.lt_succ_of_le b)

theorem interior (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (matrix (succ m)) (succ i) (succ j) ≐ cell (GaussianFrontCycle.matrix m) j i :=
  ipra_chain [lookup (Order.succ_le_succ hi) (Order.succ_le_succ hj),
    delta_congr (front_inverse hi).eqSymm (.eqRefl _),
    delta_rows (Order.succ_le_succ hj) (Order.succ_le_succ (GaussianFrontCycle.rowOf_lt hi)),
    delta_succ _ _,← GaussianFrontCycle.lookup hj hi]

theorem integer (m : PTm n) : Γ ⊢[PRAAx] integerCells (matrix m) (succ m) := by
  unfold integerCells integerRow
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

theorem matrix_zero : Γ ⊢[PRAAx] matrix (zero : PTm n) ≐ matId one := by
  have h : Γ ⊢[PRAAx] same (matrix zero) (matId one) one one := by
    unfold same row
    ipra_enter [hi,hj] using [subst_matrix,subst_matId,subst_cell]
    ipra_rw [Order.eq_zero_of_lt_one hi,Order.eq_zero_of_lt_one hj] using [subst_cell]
    exact ipra_chain [pivot _,← delta_equal _ _ (.eqRefl _),← matId_at _ _ _ (le_refl one) (le_refl one)]
  exact ipra_chain [← coordinate_of_table body one one zero,
    (same_iff_coordinates _ _ _ _).iffMpr h,coordinate_of_table _ _ _ _]

#print axioms subst_rowOf
#print axioms subst_colOf
#print axioms subst_matrix
#print axioms rowOf_zero
#print axioms rowOf_step
#print axioms rowOf_last
#print axioms rowOf_lt
#print axioms colOf_rowOf
#print axioms matrix_shape
#print axioms lookup
#print axioms pivot
#print axioms first_zero
#print axioms top_zero
#print axioms last_one
#print axioms last_zero
#print axioms delta_succ
#print axioms step
#print axioms interior
#print axioms integer
#print axioms mul_right
#print axioms gram_at
#print axioms gram_matrix
#print axioms matrix_zero

end LeanProofs.IPRA.Analysis.GaussianTailCycle
