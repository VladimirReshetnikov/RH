import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryEventualFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryEventualInterval

/-! Use a late near estimate for one request on the observation grid of another request with the same two input coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open NearRowsFixedCenter (data)
open NearRowsMeshBudget (fixed)
open NearRowsNodes (cutoffRange)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RHContourTailGrid (x)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

theorem eventual_request (b r : Request) (u m j L : PTm 1) (k : PTm 1)
    (eN : r.N = b.N) (ey : r.y = b.y)
    (hN : Γ ⊢[PRAAx] le (num 100) b.N)
    (floor : Γ ⊢[PRAAx] le (b.cofinalFloor b.tailOrder) (unit j))
    (hk : Γ ⊢[PRAAx] le (scalarAt k x) (unit j))
    (near : [b.cofinalGuard b.tailOrder, le (scalarAt k (sndT (var 0))) cutoffCoordinate] ⊢[PRAAx]
      TerminalContext.nearRow b.movingInputs (movingOrder b.tailOrder)) :
    let g := r.observation L
    (Γ ⊢[PRAAx] data g (RHContourQuery.lift r.w.J) x u m r.κ L) →
    (Γ ⊢[PRAAx] fixed (scalarAt g.source.mesh x) (scalarAt g.source.horizon x) L) →
    (Γ ⊢[PRAAx] le (pw two (two*(two*succ (scalarAt g.nearOrder x)))) (unit j)) →
    (Γ ⊢[PRAAx] cutoffRange g (unit j) (unit L) x) := by
  intro g centres mesh power
  let t := movingOrder b.tailOrder
  let G := b.cofinalGuard b.tailOrder
  let H := le (scalarAt k (sndT (var 0))) cutoffCoordinate
  have large : [G ⋏ H] ⊢[PRAAx] le (cutoffWithPlaces b.movingInputs t) cutoffCoordinate :=
    (Prf.impI (b.cofinal_large b.tailOrder)).ofNil.impE Prf.hyp0.andE₁
  have f := moving_fields_of_same_frame b r L eN ey
  have guards := b.interval_guards b.tailOrder j L hN floor
  exact NearRowsMeshTransfer.of_near_row g b.movingInputs t (RHContourQuery.lift r.w.J)
    (G ⋏ H) f.1 f.2.1 f.2.2.1 f.2.2.2 large (combine_guards G H _ near)
    x u m r.κ j L centres mesh power (eventual_interval G k j L x hk guards)

#print axioms eventual_request

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
