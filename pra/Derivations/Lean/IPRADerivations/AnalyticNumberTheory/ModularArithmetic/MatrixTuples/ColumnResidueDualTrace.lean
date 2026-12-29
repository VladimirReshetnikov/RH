import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueCoarseTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleDualAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDualTraceTransfer

/-! # The normalized coarse integral at the inverse word

Read the tested function on the coarse quotient and transpose
the resulting test. The trace now uses the forward tuple operator,
with the same convention as the regular action at a marked slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1170000
set_option maxRecDepth 24800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signatureDepth_pos keyCount coarseIntegral
  deepLifts listedLiftArgs kernelWeight traceTable actionArgs)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMatrixAverages (test_transpose)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalMatrixTranspose (transpose_transpose)
open RationalProjectedEnergy (preserves)
open RationalTranslatedRank (tupleAction tupleTable tuple_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i O : PTm n}

theorem residue_dual_trace (a h : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one))
    (op : let Q := pw p (signatureDepth a m h)
      let N := Tuple.total Q m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args Q m one))) :
    let Q := pw p (signatureDepth a m h)
    let N := Tuple.total Q m one
    let d := Tuple.total p m one
    Γ ⊢[PRAAx] coarseIntegral deepLifts (traceTable residueProgram) p m
      (keyCount p a m h) (listedLiftArgs p a m h)
      (actionArgs (kernelWeight p m a h) O N (pairT Q m)) (tupleDual p m i) ≐
      RationalMatrixAverages.test (tupleOperator p m i) (transpose (coarseRead Q p m O) d d) d := by
  intro Q N d
  have tr := residue_coarse_trace a h hf.andE₂.andE₂ hf.andE₂.andE₁ (PrimaryFamily.tupleDual.basis hf hi) op
  have act := residueAction_dual hf.andE₁ hf.andE₂.andE₁ hi
  have inv := matEq_symm (transpose_transpose (Γ := Γ) (coarseRead Q p m O) d d)
  exact ipra_chain [tr,matTrace_congr_matEq (matEq_matMul act inv),test_transpose _ _ _]

#print axioms residue_dual_trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
