import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFibreClasses
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularUnitAction

/-! # A coarse tuple trace as an average over the fine ranks

The translation on each summand is the displacement indexed by a
fine rank. All fine ranks occur once as labels, even when several
give the same translation. The outside operator is needed only
through its compression to the coarse space. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalCoordinateProjection (rows class_trace_of_compression)
open RationalDivision (reciprocal)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra
open RationalMatrixAverages (testBody)
open RationalProjectedEnergy (averageReader)
open RationalProjectedEnergy.Regular (pointAction)
open RationalTranslatedRank (tuple_action_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m a i O B : PTm n}

def fibreMean (Q p m O X : PTm n) :=
  let N := Tuple.total Q m one
  let U := pointAction (fibrePermutation true)
  multiply (reciprocal (natCode N))
    (sum (testBody U) N (RationalMatrixAverages.testData (matMul O X N N N) N (pairT N (fibreData Q p m))))

ipra_subst fibreMean [RationalArithmetic.subst_multiply,RationalDivision.subst_reciprocal,
  GaussianRationalSyntheticBounds.subst_natCode,RationalFiniteSum.subst_sum,RationalMatrixAverages.subst_testData,
  subst_matMul,subst_pairT,subst_fibreData,Tuple.subst_total]

theorem tuple_fibre_trace (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one))
    (lo : let Q := pw p a
      let N := Tuple.total Q m one
      let d := Tuple.total p m one
      let w := levelData Q p m
      let L := averageReader (pointAction (fibrePermutation true)) N (pairT N (fibreData Q p m))
        (rows raiseRank d N w) N d
      Γ ⊢[PRAAx] matEq (matMul L (matMul O (rows lowerRank N d w) N N d) d N d) B d d) :
    let Q := pw p a
    Γ ⊢[PRAAx] RationalMatrixAverages.test (tupleOperator p m (tupleBase Q p m i)) B (Tuple.total p m one) ≐
      fibreMean Q p m O (tupleOperator Q m i) := by
  have h := tupleBase_quotient hp (le_trans hp (le_base_pw ha)) hm (Common.dvd_pw p ha) hi
  unfold tupleOperator
  ipra_rw [tuple_action_at (Tuple.total p m one),tuple_action_at (Tuple.total (pw p a) m one)]
    using [RationalMatrixAverages.subst_test,subst_fibreMean]
  exact class_trace_of_compression (fibre_reaches hp hm ha) (fibre_action hp hm ha) h lo

#print axioms tuple_fibre_trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
