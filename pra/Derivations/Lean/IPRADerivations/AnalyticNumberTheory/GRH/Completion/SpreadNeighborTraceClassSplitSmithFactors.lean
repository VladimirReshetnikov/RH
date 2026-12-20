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
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qone subst_qone qadd_congr qsub_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalFiberVandermonde (delta)
open GaussianIntegerCell (isIntCell_qone isIntCell_qzero)
open GaussianIntegerCells (integerCells integerCells_matId integerCells_matAdd integerCells_matSub
  integerCells_adjoint integerCells_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedCyclotomicGramInverse (primeInv primeInv_at subst_primeInv integerCells_primeInv)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u i j A B : PTm n}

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

theorem left_integer (u t : PTm n) : Γ ⊢[PRAAx] integerCells (left u t) u :=
  integerCells_matSub (integerCells_matId u) (spike_int u t isIntCell_qone)

theorem undo_integer (u t : PTm n) : Γ ⊢[PRAAx] integerCells (undo u t) u :=
  integerCells_matAdd (integerCells_matId u) (spike_int u t isIntCell_qone)

theorem right_integer (p t : PTm n) : Γ ⊢[PRAAx] integerCells (right p t) (pred p) :=
  integerCells_matAdd (integerCells_primeInv p) (spike_int (pred p) t isIntCell_qzero)

theorem adjoint_integer (h : Γ ⊢[PRAAx] integerCells A u) : Γ ⊢[PRAAx] integerCells (adjoint A u u) u :=
  integerCells_adjoint h

theorem map_integer (a : Γ ⊢[PRAAx] integerCells A u) (b : Γ ⊢[PRAAx] integerCells B u) :
    Γ ⊢[PRAAx] integerCells (rightMap A B u u u) u :=
  integerCells_rightMap a b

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
