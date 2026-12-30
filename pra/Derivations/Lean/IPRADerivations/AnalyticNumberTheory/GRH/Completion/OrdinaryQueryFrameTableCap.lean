import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameLengths
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFrameProjectionCap

/-! # Bounding the auxiliary columns before the ordinary cut -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open RationalFrameRestriction (selected_frame_cap)
open RationalIndependentColumns (columnCap)
open RationalMatrixAlgebra (identityMat matMul)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w : RegularWitness)

theorem frame_cap_of_table {c d : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (dim : Γ ⊢[PRAAx] (markedProjection q w).columns ≐ d) :
    let e := (markedProjection q w).span
    let A := matMul (frameResponse q w) e.table e.cols e.rows e.cols
    (Γ ⊢[PRAAx] columnCap (identityMat e.cols) A e.cols e.cols c) →
      (Γ ⊢[PRAAx] columnCap (identityMat e.cols) (frameColumns q w) e.cols d c) := by
  intro e A cap
  let a := markedProjection q w
  have f := query_span_fields q w.projection.span guard
  have comm := a.first.commute_pair_action a.second (e.compression_preserves (frameResponse q w)
    f.andE₁.andE₁ f.andE₂.andE₁ (frame_response q w guard))
  have proj := (query_marked_orthogonal q w guard).andE₂
  have answer : Γ ⊢[PRAAx] columnCap (identityMat e.cols) (frameColumns q w) e.cols a.columns c :=
    selected_frame_cap e.table e.rows e.cols a.maps.projector proj comm cap
  have dim' : Γ ⊢[PRAAx] a.columns ≐ d := dim
  ipra_rw [dim'] at answer using [RationalIndependentColumns.subst_columnCap]
  exact answer

#print axioms frame_cap_of_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
