import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMassSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleRecord
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResiduePointSum

/-! # Scalar evaluation of a tuple record

A masked matrix trace against the table of a central function is
a sum of scalar weights over the packed codes. The mask uses the
scaled residue in the chosen frame, including the inverse lookup
when X is an inverse residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 25800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (pointWeights pointData subst_pointData pointOperator subst_pointOperator
  pieceModulus subst_pieceModulus pieceModulus_ge_two)
open PrimaryFamily (weightedPoint residueRecord)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalTranslatedRank (central tupleTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 2} {p m a x : PTm n}

def pieceMass (F c : PTm 2) (p a m d y z W T X x : PTm n) :=
  massSum (pointWeights F) c (pieceModulus p a) m x (pointData p a m d y z W T X)

ipra_subst pieceMass [subst_massSum,subst_pieceModulus,subst_pointData]

theorem weightedPoint_tupleRecord (F : PTm 2) (p a m d y z W T X O C : PTm n) :
    let Q := pieceModulus p a
    let N := Tuple.total Q m one
    Γ ⊢[PRAAx] weightedPoint F residueProgram p m X (tupleRecord p a m d y z W T O C) ≐
      multiply C (matTrace (matMul
        (pointOperator F residueProgram p a m d y z W T X N (pairT Q m)) O N N N) N) := by
  dsimp only [weightedPoint,tupleRecord,residueRecord]
  ipra_rw* [fst_pair,snd_pair] using [subst_multiply,subst_matTrace,subst_matMul,
    subst_pointOperator,subst_fstT,subst_sndT]

theorem weightedPoint_pieceMass (F : PTm 2) (d y z W T X C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hc : let Q := pieceModulus p a
      Γ ⊢[PRAAx] central c (Tuple.total Q m one) (Tuple.args Q m one) x) :
    let O := tupleTable c (pieceModulus p a) m one x
    Γ ⊢[PRAAx] weightedPoint F residueProgram p m X (tupleRecord p a m d y z W T O C) ≐
      multiply C (pieceMass F c p a m d y z W T X x) := by
  refine (weightedPoint_tupleRecord _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact RationalAlgebra.multiply_congr (.eqRefl _)
    (tuple_weighted_trace (pointWeights F) (pointData p a m d y z W T X) (pieceModulus_ge_two a hp) hm hc)

#print axioms weightedPoint_tupleRecord
#print axioms weightedPoint_pieceMass

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
