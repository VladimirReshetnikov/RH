import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedDeterminant
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTestMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotTraceRows

/-! # Restricted determinants from an arithmetic trace test

At each position above the first prime, test the row of ordinary
trace differences against the span of translated radical sums.
The test matrix depends only on this prime and the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily (radicalGram radicalGram_kills)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalProjectedEnergy.Regular (Span slotTraceRows slotTraces_of_rows)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness)

theorem query_determinants_of_radical_rows (H K : PTm 2) (i j x y : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (compare : let a := markedProjection q w
               let b := markedProjection q w'
               let e := a.span
               Γ ⊢[PRAAx] slotTraceRows Span.actions Span.actions e.q e.p e.d e.f
                 (radicalGram e.q e.d)
                 (a.testOperator H i x) (b.testOperator K j y)
                 e.target b.span.target e.actionCode b.span.actionCode a.columns) :
    let a := markedProjection q w
    let b := markedProjection q w'
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest H i x) a.columns)
        (determinant (b.projectedTest K j y) b.columns) := by
  have hf := (query_span_fields q w.projection.span guard).andE₁
  have h := (query_marked_radicals q w.projection.span guard).andE₁
  exact query_marked_determinants q w w' H K i j x y guard
    (slotTraces_of_rows compare (radicalGram_kills hf h))

#print axioms query_determinants_of_radical_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
