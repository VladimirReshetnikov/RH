import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularUnitAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleClassDiagonals

/-! # Reading a central function as a regular trace

For each invertible matrix the trace of translation against a
central table is its coefficient times the order of the group.
The zero extension contributes exactly zero on singular codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open PackedRectangle (size frameTest frameTest_cases subst_frameTest)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockTriangular (matMul_zero_left)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_zero matTrace_congr_matEq trace_constant)
open RationalTranslatedRank (central subst_central tuple_diagonals tupleTable subst_tupleTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 2} {p m i x X : PTm n}

def tupleMass (c : PTm 2) (p m x X : PTm n) :=
  condVal (frameTest p m m X) (multiply (natCode (Tuple.total p m one))
    (inst2 c (frameTuple p m X) x)) scalarZero

ipra_subst tupleMass [subst_condVal,subst_frameTest,subst_multiply,subst_natCode,Tuple.subst_total,
  subst_inst2,subst_frameTuple,subst_scalarZero]

theorem tuple_trace_central (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (Tuple.total p m one) (Tuple.args p m one) x)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matTrace (matMul (tupleOperator p m i) (tupleTable c p m one x) N N N) N ≐
      multiply (natCode N) (inst2 c i x) := by
  have h := tuple_diagonals hp hc
  unfold tupleOperator
  apply trace_constant
  ipra_elim h at i with [hi] using [RationalCyclicAction.translatedDiagonals,
    RationalMatrixTraceAndProjectors.subst_constantDiagonal,subst_inst2,subst_matMul]

theorem residue_trace_central (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] central c (Tuple.total p m one) (Tuple.args p m one) x)
    (hx : Γ ⊢[PRAAx] lt X (size p m m)) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matTrace (matMul (inst2 residueProgram X (pairT p m)) (tupleTable c p m one x)
      N N N) N ≐ tupleMass c p m x X := by
  ipra_rw [residueProgram_at] using [subst_matTrace,subst_matMul]
  unfold residueAction tupleMass
  ipra_cases (frameTest_cases p m m X) as [bad,good] with [hp,hm,hc,hx]
  · ipra_rw* [condVal_zero bad] using [subst_matTrace,subst_matMul]
    exact (matTrace_congr_matEq (matMul_zero_left _ _ _ _)).eqTrans (matTrace_zero _)
  ipra_rw* [condVal_one good] using [subst_matTrace,subst_matMul]
  exact tuple_trace_central hp hc (frameTuple_read_modular hp hm hx good).andE₁

#print axioms tuple_trace_central
#print axioms residue_trace_central

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
