import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMixedCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTransportedAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointCommutation

/-! # Orthogonal marks on the common cut space

The ordinary guard already gives orthogonal marks on the original
spans. A split isometric inclusion transports each mark. To obtain
commutation on the common space it suffices that both forward
operators preserve the summand and that their compressions commute
with the original group action. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open OrdinaryInvolutionQueryRule (Request)
open RationalCyclicAction (commutes)
open RationalEqualizerTrace (cutMark transport_orthProjector transport_commutes_of_restrict
  cutMark_of_adjoint)
open RationalInvariantSubspace (restrict)
open RationalMatrixAlgebra (matMul matEq identityMat)
open RationalMetricTraceInequalities (selfAdjoint orthProjector scaledAdjoint)
open RationalProjectedEnergy (preserves)
open RationalProjectedEnergy.Regular (Span slot_projector)
open RationalSymmetricFactorization (symmetric positivePivots)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w : RegularWitness)
  {G A T S C D m δ : PTm 1}

theorem query_marked_orthogonal (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let a := markedProjection q w
    let e := a.span
    Γ ⊢[PRAAx] symmetric e.metric e.target ⋏ orthProjector e.metric a.maps.projector e.target := by
  intro a e
  have data := query_slot_comparison q w w guard
  ipra_rcases e.laws data.andE₁ data.andE₂.andE₁ as ⟨_,gs,_,iso,act⟩
  exact .andI gs (slot_projector data iso act)

def cutPlacement (G A T C D m : PTm 1) :=
  let a := (markedProjection q w).span
  let r := a.target
  matEq (matMul D C r m r) (identityMat r) r r ⋏
  matEq (matMul G C m m r) (matMul (transpose D r m) a.metric m r r) m r ⋏
  commutes (matMul C D m r m) A m ⋏ commutes (matMul C D m r m) T m ⋏
  preserves Span.actions (restrict C D A m r) a.N r a.actionCode ⋏
  preserves Span.actions (restrict C D T m r) a.N r a.actionCode

theorem query_cut_mark (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (placement : Γ ⊢[PRAAx] cutPlacement q w G A T C D m) :
    let P := transportedMark q w C D m
    Γ ⊢[PRAAx] cutMark A T S P m ⋏ selfAdjoint G P m := by
  let a := markedProjection q w
  have h := query_marked_orthogonal q w guard
  ipra_obtain ⟨ret,metric,ca,ct,pa,pt⟩ := placement
  have proj := transport_orthProjector gs h.andE₁ h.andE₂ ret metric
  have x := transport_commutes_of_restrict ret ca (a.first.commute_pair_action a.second pa)
  have y := transport_commutes_of_restrict ret ct (a.first.commute_pair_action a.second pt)
  exact .andI (cutMark_of_adjoint gs gp proj.andE₁ proj.andE₂ x y adj) proj.andE₂

#print axioms query_marked_orthogonal
#print axioms query_cut_mark

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
