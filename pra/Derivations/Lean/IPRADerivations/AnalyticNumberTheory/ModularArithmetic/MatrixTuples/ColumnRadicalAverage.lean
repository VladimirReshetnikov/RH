import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnConjugatedAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTestRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowAverages

/-! # Row inclusion for a factored average over the radical

The outer matrices stay fixed across the rectangular labels. Pulling
them outside the sum exhibits a left multiple of a single translate.
Averaging preserves its row space, even at length zero. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 19600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalGreedySubspaceSelection (matAvg matSum)
open RationalInnerInverse (inRows rows_of_factor inRows_matAvg_of_matSum)
open RationalMatrixAlgebra
open RationalMatrixAverages (factors_sum)
open RationalSignedPairing (moved moved_at)
open RationalTranslatedRank (tupleAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B : PTm 2} {p m b g A y : PTm n}

def radicalOperatorData (p m b : PTm n) :=
  pairT (radicalData p m b) (pairT (Tuple.total p m one) (Tuple.args p m one))

ipra_subst radicalOperatorData [subst_radicalData,subst_pairT,Tuple.subst_total,Tuple.subst_args]

theorem radicalOperator_at (p m b R : PTm n) :
    Γ ⊢[PRAAx] inst2 (moved radicalTupleAt tupleAction) R (radicalOperatorData p m b) ≐
      tupleOperator p m (radicalTuple p m b R) :=
  (moved_at _ _ _ _ _).eqTrans (congrInst2 _ (radicalTuple_at _ _ _ _) (.eqRefl _))

theorem radicalAverage_rows
    (h : let N := Tuple.total p m one
      Γ ⊢[PRAAx] RationalMatrixAverages.factors (moved radicalTupleAt tupleAction) B A (tupleOperator p m g) N N
        (PackedRectangle.size p b (monus m b)) (radicalOperatorData p m b) y) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalTranslate p m b g)
      (matAvg B (PackedRectangle.size p b (monus m b)) y N) N N N := by
  have e := (factors_sum h _).impE (le_refl _)
  apply inRows_matAvg_of_matSum
  exact rows_of_factor (matEq_trans (matEq_symm e) (matMul_assoc _ _ _ _ _ _ _))

#print axioms radicalOperator_at
#print axioms radicalAverage_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
