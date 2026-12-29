import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleBasisChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnParabolicReindex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSingularRight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleAction

/-! # Acting on packed matrices with zero on singular inputs

A group tuple acts by its regular matrix. Extend this reader by zero
to singular matrices. Right multiplication by any tuple still acts
by matrix multiplication on every in-range code. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open PackedRectangle (size mul frameTest frameTest_cases frameTest_singular_right subst_frameTest)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left)
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalTranslatedRank (tupleAction tuple_action)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i j X Y : PTm n}

def tupleOperator (p m i : PTm n) :=
  inst2 tupleAction i (pairT (Tuple.total p m one) (Tuple.args p m one))

def residueAction (p m X : PTm n) :=
  let N := Tuple.total p m one
  condVal (frameTest p m m X) (tupleOperator p m (frameTuple p m X)) (zeroMat N N)

ipra_subst tupleOperator [subst_inst2,subst_pairT,Tuple.subst_total,Tuple.subst_args]
ipra_subst residueAction [subst_condVal,subst_frameTest,subst_tupleOperator,subst_frameTuple,
  subst_zeroMat,Tuple.subst_total]

theorem tupleReads.acts (hf : Γ ⊢[PRAAx] field p m) (h : Γ ⊢[PRAAx] tupleReads p m i X) :
    Γ ⊢[PRAAx] residueAction p m X ≐ tupleOperator p m i := by
  have test := tupleWord_frame hf h.andE₁
  ipra_rw [h.andE₂] at test using [subst_frameTest]
  refine (condVal_one test).eqTrans ?_
  ipra_rw [tupleReads.index hf h] using [subst_tupleOperator]

theorem tupleOperator_mul (hf : Γ ⊢[PRAAx] field p m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (tupleOperator p m (tupleMul p m i j))
      (matMul (tupleOperator p m i) (tupleOperator p m j) N N N) N N :=
  action_mul (tuple_action m one hf.andE₁) hi hj

theorem residueAction_right (hf : Γ ⊢[PRAAx] field p m) (hx : Γ ⊢[PRAAx] lt X (size p m m))
    (hy : Γ ⊢[PRAAx] tupleReads p m j Y) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (residueAction p m (mul p m m m X Y))
      (matMul (residueAction p m X) (tupleOperator p m j) N N N) N N := by
  ipra_cases (frameTest_cases p m m X) as [bad,good] with [hf,hx,hy]
  · unfold residueAction
    ipra_rw [condVal_zero (frameTest_singular_right Y hf.andE₁ bad),condVal_zero bad]
      using [subst_matEq,subst_matMul]
    exact matEq_symm (matMul_zero_left _ _ _ _)
  · have h := frameTuple_read hf hx good
    have xy := tupleReads.mul hf h hy
    ipra_rw [tupleReads.acts hf xy,tupleReads.acts hf h] using [subst_matEq,subst_matMul]
    exact tupleOperator_mul hf h.andE₁ hy.andE₁

#print axioms tupleReads.acts
#print axioms tupleOperator_mul
#print axioms residueAction_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
