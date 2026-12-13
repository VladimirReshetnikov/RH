import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSpike

/-! Two different bases for a block of size p − 1. Write U for
the row of ones off the chosen index t. The left factor is I − U.
The right factor is I + J with the tt entry reduced by one. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

def left (u t : PTm n) := matSub (matId u) (spike u t qone) u u
def undo (u t : PTm n) := matAdd (matId u) (spike u t qone) u u
def right (p t : PTm n) :=
  matAdd (primeInv p) (spike (pred p) t qzero) (pred p) (pred p)
def back (u t : PTm n) := rightMap (left u t) (adjoint (left u t) u u) u u u

ipra_subst left [subst_matSub,subst_matId,subst_spike,subst_qone]
ipra_subst undo [subst_matAdd,subst_matId,subst_spike,subst_qone]
ipra_subst right [subst_matAdd,subst_primeInv,subst_spike,subst_qzero]
ipra_subst back [subst_rightMap,subst_left,subst_adjoint]

theorem left_at (t : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell (left u t) i j ≐ qsub (delta i j) (qmul (delta t i) (qsub qone (delta t j))) :=
  (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    (qsub_congr (matId_at _ _ _ hi hj) (spike_at _ _ hi hj))

theorem undo_at (t : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell (undo u t) i j ≐ qadd (delta i j) (qmul (delta t i) (qsub qone (delta t j))) :=
  (matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    (qadd_congr (matId_at _ _ _ hi hj) (spike_at _ _ hi hj))

theorem right_at (t : PTm n) (hi : Γ ⊢[PRAAx] lt i (pred p)) (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    Γ ⊢[PRAAx] cell (right p t) i j ≐
      qadd (qadd (delta i j) qone) (qmul (delta t i) (qsub qzero (delta t j))) :=
  (matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    (qadd_congr (primeInv_at _ _ _ hi hj) (spike_at _ _ hi hj))

theorem left_integer (u t : PTm n) : Γ ⊢[PRAAx] integerCells (left u t) u := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] using [subst_left,subst_isIntCell,subst_cell]
  exact isIntCell_congr (matSub_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_qadd (isIntCell_congr (matId_at _ _ _ hi hj).eqSymm (isIntCell_delta _ _))
      (isIntCell_qnegative (integerCells_at (spike_int _ _ isIntCell_qone) hi hj)))

theorem undo_integer (u t : PTm n) : Γ ⊢[PRAAx] integerCells (undo u t) u := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] using [subst_undo,subst_isIntCell,subst_cell]
  exact isIntCell_congr (matAdd_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_qadd (isIntCell_congr (matId_at _ _ _ hi hj).eqSymm (isIntCell_delta _ _))
      (integerCells_at (spike_int _ _ isIntCell_qone) hi hj))

theorem right_integer (p t : PTm n) : Γ ⊢[PRAAx] integerCells (right p t) (pred p) := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] using [subst_right,subst_isIntCell,subst_cell]
  exact isIntCell_congr (matAdd_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_qadd (integerCells_at (SpreadCodedCyclotomicGramInverse.integerCells_primeInv _) hi hj)
      (integerCells_at (spike_int _ _ isIntCell_qzero) hi hj))

theorem adjoint_integer (h : Γ ⊢[PRAAx] integerCells A u) : Γ ⊢[PRAAx] integerCells (adjoint A u u) u := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [h] using [subst_adjoint,subst_isIntCell,subst_cell,subst_integerCells]
  have e := integerCells_at h hj hi
  have c := (point_congr e.andE₂).eqTrans ((GaussianRationalConjugation.point_embed _).eqTrans e.andE₂.eqSymm)
  exact isIntCell_congr ((adjoint_at _ _ _ _ _ hj hi).eqTrans c).eqSymm e

theorem map_integer (a : Γ ⊢[PRAAx] integerCells A u) (b : Γ ⊢[PRAAx] integerCells B u) :
    Γ ⊢[PRAAx] integerCells (rightMap A B u u u) u := by
  have h := integerCells_matrixProduct a b
  have e := SpreadCodedTowerHenselSeed.rightMap_same_matrixProduct (Γ := Γ) A B u
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [h,e] using [subst_same,subst_integerCells,subst_rightMap,subst_isIntCell,subst_cell]
  exact isIntCell_congr (read e hi hj).eqSymm (integerCells_at h hi hj)

theorem back_integer (u t : PTm n) : Γ ⊢[PRAAx] integerCells (back u t) u :=
  map_integer (left_integer u t) (adjoint_integer (left_integer u t))

#print axioms left_at
#print axioms undo_at
#print axioms right_at
#print axioms left_integer
#print axioms undo_integer
#print axioms right_integer
#print axioms adjoint_integer
#print axioms map_integer
#print axioms back_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
