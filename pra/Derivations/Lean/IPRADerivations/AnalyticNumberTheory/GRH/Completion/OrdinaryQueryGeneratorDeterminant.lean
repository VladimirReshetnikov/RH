import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCutGeometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratorDeterminant

/-! # Ordinary determinants from fixed generators at an auxiliary place

Use separate ordinary witnesses for the cut and coarse spaces.
The marked kernels come from the guard. At the cut level it suffices
that K and T preserve the group action. The backward action is
controlled by the adjoint law. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily (radicalGram)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalCyclicAction (flip)
open RationalEqualizerTrace (generatorCut generatorMark meanRestriction)
open RationalIndependentColumns (restricted_idempotent)
open RationalProjectedEnergy (preserves)
open RationalProjectedEnergy.Regular (Span generatorRows restricted_determinants_of_generatorRows)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness)

def queryGenerator (K T S e c δ : PTm 1) :=
  let a := (markedProjection q w).span
  generatorCut a.metric K T S e c δ a.target ⋏
  preserves Span.actions K a.N a.target a.actionCode ⋏
  preserves Span.actions T a.N a.target a.actionCode

def queryMean (H : PTm 2) (i x K e V L : PTm 1) :=
  let a := markedProjection q w
  let b := markedProjection q w'
  meanRestriction K e a.maps.projector a.span.target
    (b.testOperator H i x) b.maps.projector V L b.span.target

def queryGeneratorRows (K T K' T' k : PTm 1) :=
  let a := (markedProjection q w).span
  let b := (markedProjection q w').span
  generatorRows Span.actions Span.actions a.q a.p a.d a.f (radicalGram a.q a.d)
    a.metric K T b.metric K' T' a.target b.target a.actionCode b.actionCode k

theorem query_generator_mark {K T S e c δ : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (cut : Γ ⊢[PRAAx] queryGenerator q w K T S e c δ) :
    let a := markedProjection q w
    Γ ⊢[PRAAx] generatorMark a.span.metric K T a.maps.projector a.span.target := by
  intro a
  ipra_obtain ⟨_,pk,pt⟩ := cut
  exact .andI (query_marked_orthogonal q w guard).andE₂
    (.andI (flip (a.first.commute_pair_action a.second pk))
      (flip (a.first.commute_pair_action a.second pt)))

theorem query_determinants_of_generators (u u' : RegularWitness) (H J : PTm 2) (i j x y : PTm 1)
    {K T S e K' T' S' e' c δ V L W R : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (left : Γ ⊢[PRAAx] queryGenerator q u K T S e c δ)
    (right : Γ ⊢[PRAAx] queryGenerator q u' K' T' S' e' c δ)
    (l : Γ ⊢[PRAAx] queryMean q u w H i x K e V L)
    (t : Γ ⊢[PRAAx] queryMean q u' w' J j y K' e' W R)
    (rows : Γ ⊢[PRAAx] queryGeneratorRows q u u' K T K' T' (markedProjection q w).columns) :
    let a := markedProjection q w
    let b := markedProjection q w'
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest H i x) a.columns)
        (determinant (b.projectedTest J j y) b.columns) := by
  intro a b
  have fields := query_span_fields q w.projection.span guard
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have p := query_marked_orthogonal q w guard
  have r := query_marked_orthogonal q w' guard
  have f := a.first.commute_pair_action a.second (a.span.operator_preserves H i x hq hp)
  have g := b.first.commute_pair_action b.second (b.span.operator_preserves J j y hq hp)
  exact restricted_determinants_of_generatorRows left.andE₁ right.andE₁
    (query_generator_mark q u guard left) (query_generator_mark q u' guard right)
    (query_slot_comparison q u u' guard) l t
    (restricted_idempotent p.andE₁ (a.span.laws hq hp).andE₂.andE₂.andE₁ p.andE₂.andE₁ f)
    (restricted_idempotent r.andE₁ (b.span.laws hq hp).andE₂.andE₂.andE₁ r.andE₂.andE₁ g) rows

#print axioms query_generator_mark
#print axioms query_determinants_of_generators

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
