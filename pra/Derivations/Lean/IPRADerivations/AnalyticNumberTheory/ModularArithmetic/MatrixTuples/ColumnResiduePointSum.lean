import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueRow
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueTrace

/-! # Reading the scalar residue sum at a column

A summand is its coefficient times the trace of the action restricted
to the inverse of the column word. The data can vary from one piece
to the next. The evaluated formula needs no occupancy hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 28200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (pointOperator subst_pointOperator)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum subst_sum)
open RationalInnerInverse (singleRowSum_at)
open RationalMatrixAlgebra (matMul subst_matMul cell_congr)
open RationalMatrixAverages (weightedEntry_at)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2} {p m j N x D : PTm n}

def weightedPoint (F V : PTm 2) (p m X e : PTm n) :=
  let k := fstT e
  let h := fstT (sndT e)
  let r := sndT (sndT e)
  let s := sndT (fstT r)
  let A := pointOperator F V p (fstT (fstT k)) m (sndT (fstT k)) (fstT (sndT k)) (sndT (sndT k))
    (fstT h) (sndT h) X s (fstT (sndT r))
  multiply (sndT (sndT r)) (matTrace (matMul A (fstT (fstT r)) s s s) s)

ipra_subst weightedPoint [subst_multiply,subst_matTrace,subst_matMul,subst_pointOperator,subst_fstT,
  subst_sndT]

theorem residueRowTerm_at (F V H : PTm 2) (x i : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] inst2 (residueRowTerm F V H) i (residueRowData p m x j) ≐
      weightedPoint F V p m (tupleDual p m j) (inst2 H i x) := by
  refine (weightedEntry_at _ _ _ _ _ _ _).eqTrans ?_
  refine multiply_congr (residueScalar_at H x i) ?_
  exact (cell_congr (residueMatrices_at F V H p m x i) (.eqRefl _) (.eqRefl _)).eqTrans
    (residueSum_unit_trace F V _ _ _ _ _ _ _ _ _ hf hj)

def pointTerms (F V H : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  let e := sndT (var 1)
  weightedPoint F V (fstT d) (sndT d) (fstT e) (inst2 H (var 0) (sndT e))

def pointSum (F V H : PTm 2) (p m X N x : PTm n) :=
  sum (pointTerms F V H) N (pairT (pairT p m) (pairT X x))

ipra_subst pointSum [subst_sum,subst_pairT]

theorem pointTerms_at (F V H : PTm 2) (p m X x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pointTerms F V H) i (pairT (pairT p m) (pairT X x)) ≐
      weightedPoint F V p m X (inst2 H i x) := by
  ipra_eval! [pointTerms,subst_weightedPoint,subst_inst2]

theorem residueRow_sum (F V H : PTm 2) (N x : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] sum (residueRowTerm F V H) N (residueRowData p m x j) ≐
      pointSum F V H p m (tupleDual p m j) N x := by
  apply RationalFiniteSum.sum_ext
  unfold RationalFiniteSum.termwiseEq
  ipra_enter [_hi] with [hf,hj] using [subst_field,Tuple.subst_total,subst_rationalEq,
    RationalFiniteSum.subst_term,subst_pairT,subst_tupleDual,subst_residueRowData]
  exact rationalEq_of_eq ((residueRowTerm_at F V H _ _ hf hj).eqTrans
    (pointTerms_at F V H _ _ _ _ _).eqSymm)

theorem residueRow_at (hf : Γ ⊢[PRAAx] field p m) (h : Γ ⊢[PRAAx] residueRow F V H p m N x D)
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] rationalEq (cell D zero j) (pointSum F V H p m (tupleDual p m j) N x) :=
  rationalEq_trans (singleRowSum_at h.andE₂ hj) (rationalEq_of_eq (residueRow_sum F V H N x hf hj))

#print axioms residueRowTerm_at
#print axioms pointTerms_at
#print axioms residueRow_sum
#print axioms residueRow_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
