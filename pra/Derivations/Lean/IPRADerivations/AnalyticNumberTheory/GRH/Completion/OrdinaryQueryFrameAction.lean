import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRestrictionOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCorrespondences
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratedRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularResponse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFrameRestriction

/-! # A nonsingular operator on the ordinary marked subspace

Use the span table W itself as the last factor of the operator.
The first factor can be any equivariant return map. Choosing the
transpose gives a nonzero determinant without a separate rank test
on the columns of W. -/

set_option autoImplicit false
set_option maxHeartbeats 5250000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open OrdinaryInvolutionQueryRule (Request)
open RationalIndependentColumns (columnSelector imageOperator restricted_idempotent selected_factorization)
open RationalOrthogonalBasis (absorbBasis)
open RationalIdentityMetric (sym pivots)
open RationalInvariantSubspace (generated_action)
open RationalMatrixAlgebra
open RationalFullRankSolver (fullColumns)
open RationalPrimeValuation (nonzero)
open RationalFrameRestriction (det_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w : RegularWitness) (R : PTm 1)

def markedInclusion :=
  let a := markedProjection q w
  let e := a.span
  absorbBasis e.metric zero a.maps.projector e.target zero e.target

def ambientInclusion :=
  let a := markedProjection q w
  let e := a.span
  matMul e.basis (markedInclusion q w) e.rows e.target a.columns

def responseTest :=
  let a := markedProjection q w
  let e := a.span
  imageOperator e.metric a.maps.projector (e.compression R) e.target

def responseDet := determinant (responseTest q w R) (markedProjection q w).columns

def frameResponse :=
  let e := (markedProjection q w).span
  transpose e.table e.rows e.cols

theorem response_action (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (h : Γ ⊢[PRAAx] (markedProjection q w).span.response R) :
    let a := markedProjection q w
    let e := a.span
    let V := ambientInclusion q w
    let Z := columnSelector (identityMat e.rows) e.table e.rows e.cols e.target
    Γ ⊢[PRAAx] fullColumns V e.rows a.columns ⋏
      matEq (matMul e.table (matMul Z (markedInclusion q w) e.cols e.target a.columns)
        e.rows e.cols a.columns) V e.rows a.columns ⋏
      matEq (matMul V (responseTest q w R) e.rows a.columns a.columns)
        (matMul e.table (matMul R V e.cols e.rows a.columns) e.rows e.cols a.columns)
        e.rows a.columns := by
  let a := markedProjection q w
  let e := a.span
  have fields := query_span_fields q w.projection.span guard
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have p := query_marked_orthogonal q w guard
  have action := restricted_idempotent p.andE₁ (e.laws hq hp).andE₂.andE₂.andE₁ p.andE₂.andE₁
    (a.first.commute_pair_action a.second (e.compression_preserves R hq hp h))
  have fac := selected_factorization _ e.table e.rows e.cols (sym (Γ := Γ) e.rows) (pivots e.rows)
  exact generated_action fac.andE₁ fac.andE₂.andE₁ fac.andE₂.andE₂
    (matEq_refl (matMul e.table R e.rows e.cols e.rows) e.rows e.rows) action

theorem frame_response (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    Γ ⊢[PRAAx] (markedProjection q w).span.response (frameResponse q w) := by
  have fields := query_span_fields q w.projection.span guard
  exact (markedProjection q w).span.transpose_response fields.andE₁.andE₁ fields.andE₂.andE₁

theorem frame_nonzero (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    Γ ⊢[PRAAx] nonzero (responseDet q w (frameResponse q w)) := by
  have g := response_action q w (frameResponse q w) guard (frame_response q w guard)
  exact det_nonzero g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂

#print axioms response_action
#print axioms frame_response
#print axioms frame_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
