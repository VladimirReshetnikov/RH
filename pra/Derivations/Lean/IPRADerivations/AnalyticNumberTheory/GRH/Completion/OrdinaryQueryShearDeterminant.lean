import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShiftedRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearGenerators

/-! # Ordinary query determinants from finite shear presentations

The two generator cuts and restrictions of their means remain
inputs. For the trace comparison it suffices to split the
required shifted sums into a common column and residual terms
admitting finite presentations in every slot. -/

set_option autoImplicit false
set_option maxHeartbeats 3280000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves (Presentation)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness)
  (left right : Presentation) (F G : PTm 2)

def queryShearExpansions (K T K' T' k : PTm 1) :=
  let a := (markedProjection q w).span
  let b := (markedProjection q w').span
  left.generators right F G a.q a.p a.d a.f a.m b.m
    a.basis a.reader a.metric K T a.target b.basis b.reader b.metric K' T' b.target k

theorem query_shiftedRows_of_shears {K T K' T' k : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (exp : Γ ⊢[PRAAx] queryShearExpansions q w w' left right F G K T K' T' k) :
    Γ ⊢[PRAAx] queryShiftedRows q w w' K T K' T' k := by
  have fields := query_span_fields q w.projection.span guard
  dsimp only [queryShearExpansions] at exp
  exact left.generator_rows right fields.andE₁.andE₁ fields.andE₂.andE₁ exp

theorem query_determinants_of_shears (u u' : RegularWitness) (H J : PTm 2) (i j x y : PTm 1)
    {K T S e K' T' S' e' c δ V L W R : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (cut : Γ ⊢[PRAAx] queryGenerator q u K T S e c δ)
    (cut' : Γ ⊢[PRAAx] queryGenerator q u' K' T' S' e' c δ)
    (l : Γ ⊢[PRAAx] queryMean q u w H i x K e V L)
    (t : Γ ⊢[PRAAx] queryMean q u' w' J j y K' e' W R)
    (exp : Γ ⊢[PRAAx] queryShearExpansions q u u' left right F G K T K' T'
      (markedProjection q w).columns) :
    let a := markedProjection q w
    let b := markedProjection q w'
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest H i x) a.columns)
        (determinant (b.projectedTest J j y) b.columns) :=
  query_determinants_of_generators q w w' u u' H J i j x y guard cut cut' l t
    (query_generatorRows_of_shifted q u u' guard
      (query_shiftedRows_of_shears q u u' left right F G guard exp))

#print axioms query_shiftedRows_of_shears
#print axioms query_determinants_of_shears

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
