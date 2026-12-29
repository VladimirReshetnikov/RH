import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceWeightedMatch

/-! # Weighted regular traces as scalar sums of a central function

D supplies arbitrary weights on the packed matrices. A trace
against the translation table of c reads one scalar per code.
The scalar is zero on singular codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle (size subst_size)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weighted_trace_of_match weightedTraceMatch)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalTranslatedRank (central subst_central tupleTable subst_tupleTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 2} {p m x : PTm n}

def massData (p m x w : PTm n) := pairT (pairT p m) (pairT x w)

def massTerms (D c : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  multiply (inst2 D (var 0) (sndT v)) (tupleMass c (fstT u) (sndT u) (fstT v) (var 0))

def massSum (D c : PTm 2) (p m x w : PTm n) :=
  sum (massTerms D c) (size p m m) (massData p m x w)

ipra_subst massData
ipra_subst massSum [subst_sum,subst_size,subst_massData]

theorem massTerms_at (D c : PTm 2) (p m x w k : PTm n) :
    Γ ⊢[PRAAx] inst2 (massTerms D c) k (massData p m x w) ≐
      multiply (inst2 D k w) (tupleMass c p m x k) := by
  ipra_eval! [massTerms,massData,subst_multiply,subst_inst2,subst_tupleMass]

theorem tuple_weighted_trace (D : PTm 2) (w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] central c (Tuple.total p m one) (Tuple.args p m one) x) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matTrace (matMul (weighted D residueProgram (size p m m) w (pairT p m) N)
      (tupleTable c p m one x) N N N) N ≐ massSum D c p m x w := by
  apply weighted_trace_of_match
  unfold weightedTraceMatch
  ipra_enter [hk] with [hp,hm,hc] using [subst_rationalEq,subst_multiply,subst_inst2,subst_matTrace,
    subst_matMul,subst_tupleTable,subst_pairT,subst_massData,subst_size,Tuple.subst_total,
    Tuple.subst_args,subst_central]
  apply rationalEq_of_eq
  exact (RationalAlgebra.multiply_congr (.eqRefl _) (residue_trace_central hp hm hc hk)).eqTrans
    (massTerms_at _ _ _ _ _ _ _).eqSymm

#print axioms massTerms_at
#print axioms tuple_weighted_trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
