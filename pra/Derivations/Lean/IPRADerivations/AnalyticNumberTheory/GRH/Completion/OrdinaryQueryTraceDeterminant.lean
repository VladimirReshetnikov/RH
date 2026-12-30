import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShiftedRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTraceGenerators

/-! # Ordinary query determinants from trace approximations

The two generator cuts and their mean restrictions reduce the
determinant comparison to finitely many trace tests. Each slot
can use a different list at its own required precision. -/

set_option autoImplicit false
set_option maxHeartbeats 3280000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily (traceGenerators traceGenerator_rows)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness) (F V H : PTm 2)

def queryTraceApproximations (K T K' T' k : PTm 1) :=
  let a := (markedProjection q w).span
  let b := (markedProjection q w').span
  traceGenerators F V H a.q a.p a.d a.f a.m b.m
    a.basis a.reader a.metric K T a.target b.basis b.reader b.metric K' T' b.target k

theorem query_shiftedRows_of_traceApproximations {K T K' T' k : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (approx : Γ ⊢[PRAAx] queryTraceApproximations q w w' F V H K T K' T' k) :
    Γ ⊢[PRAAx] queryShiftedRows q w w' K T K' T' k := by
  have fields := query_span_fields q w.projection.span guard
  dsimp only [queryTraceApproximations] at approx
  exact traceGenerator_rows fields.andE₁ fields.andE₂.andE₁ approx

theorem query_determinants_of_traceApproximations (u u' : RegularWitness) (I J : PTm 2) (i j x y : PTm 1)
    {K T S e K' T' S' e' c δ X L W R : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (cut : Γ ⊢[PRAAx] queryGenerator q u K T S e c δ)
    (cut' : Γ ⊢[PRAAx] queryGenerator q u' K' T' S' e' c δ)
    (l : Γ ⊢[PRAAx] queryMean q u w I i x K e X L)
    (t : Γ ⊢[PRAAx] queryMean q u' w' J j y K' e' W R)
    (approx : Γ ⊢[PRAAx] queryTraceApproximations q u u' F V H K T K' T'
      (markedProjection q w).columns) :
    let a := markedProjection q w
    let b := markedProjection q w'
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest I i x) a.columns)
        (determinant (b.projectedTest J j y) b.columns) :=
  query_determinants_of_generators q w w' u u' I J i j x y guard cut cut' l t
    (query_generatorRows_of_shifted q u u' guard
      (query_shiftedRows_of_traceApproximations q u u' F V H guard approx))

#print axioms query_shiftedRows_of_traceApproximations
#print axioms query_determinants_of_traceApproximations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
