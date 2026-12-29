import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedSeeds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeRank
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnVanishingProjector

/-! # Cancellation on both matrices of marked seeds

The ordinary level uses all allowed factors, with at least one
factor from the marked span. The test acts on the same seed matrices
whose ranks give the local coverage estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open ModularArithmetic.ColumnFrames.PrimaryFamily (radicalSeedTest vanishing_tensor_seeds)
open OrdinaryInvolutionQueryRule (Request)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w : RegularWitness) {b : PTm 1}

theorem query_marked_cancellation (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b (querySpan q w.projection.span).d) :
    let e := querySpan q w.projection.span
    let v := markedSeeds q w
    Γ ⊢[PRAAx] radicalSeedTest e.q e.d e.f b v.W ⋏ radicalSeedTest e.p e.d e.f b v.Y := by
  intro e v
  have h := query_span_fields q w.projection.span guard
  have t := query_marked_radicals q w.projection.span guard
  let a := markedPlaces q w
  exact .andI (vanishing_tensor_seeds a.leftAllowed e.f h.andE₁ t.andE₁ hl hb)
    (vanishing_tensor_seeds a.rightAllowed e.f h.andE₂ t.andE₂ hl hb)

#print axioms query_marked_cancellation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
