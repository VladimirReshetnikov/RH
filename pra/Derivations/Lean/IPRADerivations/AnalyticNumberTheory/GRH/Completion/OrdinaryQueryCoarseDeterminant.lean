import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCutGeometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoarseDeterminant

/-! # Coarse marked determinants from self-adjoint cut witnesses

Use the marked projections and test operators on the two original
coarse spans. The common space and the two marks on it refer to the
auxiliary cut level. For each coarse power one needs a cut comparison
and two identifications of its restriction to the coarse spaces. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalEqualizerTrace (coarseTests determinants_of_coarseTests)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness)

theorem query_determinants_of_coarse_tests (H K : PTm 2) (i j x y : PTm 1)
    {G T S e c X Y m N V L W R : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (tests : let a := markedProjection q w
             let b := markedProjection q w'
             Γ ⊢[PRAAx] coarseTests G T S e c X Y m N
               a.span.metric (a.testOperator H i x) a.maps.projector V L a.span.target
               b.span.metric (b.testOperator K j y) b.maps.projector W R b.span.target a.columns) :
    let a := markedProjection q w
    let b := markedProjection q w'
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest H i x) a.columns)
        (determinant (b.projectedTest K j y) b.columns) := by
  intro a b
  have fields := query_span_fields q w.projection.span guard
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have p := query_marked_orthogonal q w guard
  have r := query_marked_orthogonal q w' guard
  have u := a.first.commute_pair_action a.second (a.span.operator_preserves H i x hq hp)
  have v := b.first.commute_pair_action b.second (b.span.operator_preserves K j y hq hp)
  exact determinants_of_coarseTests p.andE₁ (a.span.laws hq hp).andE₂.andE₂.andE₁
    r.andE₁ (b.span.laws hq hp).andE₂.andE₂.andE₁ p.andE₂ r.andE₂ u v tests

#print axioms query_determinants_of_coarse_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
