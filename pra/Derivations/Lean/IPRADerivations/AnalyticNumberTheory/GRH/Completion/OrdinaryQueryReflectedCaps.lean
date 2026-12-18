import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCalibratedInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexQuoteRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorSplit

/-! # Uniform bounds for ordinary queries with a computed partner table

Use the original field and addresses. The selected rank, both sets of
addresses, sampling mesh and frame comparison are then recovered from
the orbit and a single lower bound at the chosen embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadRamifiedIndex (RegularWitness OrbitWitness)
open TerminalLatticeSample (fieldInput)

variable (r : Request) (w : RegularWitness) (K U C A Q : PTm 1)
variable (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
variable (hq : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two w.projection.span.q)
variable (hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two w.projection.span.p)
variable (orbit : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.orbit.orbitData r.movingInputs
  (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))
variable (field : [r.supplyGuard r.tailOrder] ⊢[PRAAx] fieldInput w.orbit.profile w.frame.cut
  (w.orbit.selectedRank r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)))
variable (addresses : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.originalAddresses r.movingInputs
  (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))

include hN hq hp orbit field addresses in
theorem reflected_caps
    (checks : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.reflectedChecks r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs) K U C)
    (rest : let S := r.movingInputs
      let t := movingOrder r.tailOrder
      let D := fieldDiscriminant S
      [r.supplyGuard r.tailOrder] ⊢[PRAAx] (w.reflected S t D K U C).quoteRemainder S t D K) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let D := fieldDiscriminant S
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (w.reflected S t D K U C).uniformCaps S t D K := by
  intro S t D
  have inputs := reflected_input r w U C K hN orbit field addresses
  have frame := w.frame_of_reflected S t D K U C hq hp (query_rank_bounds r w hN orbit) field checks
  exact (w.reflected S t D K U C).caps_of_quote S t D K inputs
    (.andI checks.andE₂.andE₂.andE₁ frame) rest

include hN hq hp orbit field addresses in
theorem split_caps
    (checks : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.splitChecks r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs) K U A Q)
    (rest : let S := r.movingInputs
      let t := movingOrder r.tailOrder
      let D := fieldDiscriminant S
      [r.supplyGuard r.tailOrder] ⊢[PRAAx] (w.splitFrame S t D K U A Q).quoteRemainder S t D K) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let D := fieldDiscriminant S
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (w.splitFrame S t D K U A Q).uniformCaps S t D K := by
  intro S t D
  have inputs := reflected_input r w U (w.splitImage A Q) K hN orbit field addresses
  have frame := w.frame_of_split S t D K U A Q hq hp (query_rank_bounds r w hN orbit) field checks
  let e := ((w.splitFrame S t D K U A Q).quotedSelection S t D K).frame
  have label : [r.supplyGuard r.tailOrder] ⊢[PRAAx] lt e.i e.trace.degree := by
    simp only [e,RegularWitness.splitFrame,RegularWitness.reflected,RegularWitness.reserved,
      RegularWitness.calibrated,RegularWitness.withPartners,RegularWitness.withPrefix,
      RegularWitness.withMirror,RegularWitness.mirrorSeed,RegularWitness.withGramHeight,
      RegularWitness.quotedSelection,RegularWitness.uniformQuote,RegularWitness.uniformRatios,
      RegularWitness.selected,RegularWitness.prepared,OrbitWitness.withBasis,
      OrbitWitness.profile,TerminalTraceGram.Data.withBasis,RegularWitness.orbit,
      RegularWitness.computedRatios,RegularWitness.withRatios,OrbitWitness.withRatios,
      TerminalLatticeSample.ratioData]
    exact checks.andE₂.andE₂.andE₁
  exact (w.splitFrame S t D K U A Q).caps_of_quote S t D K inputs (.andI label frame) rest

include orbit in
theorem reflected_orbit :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let D := fieldDiscriminant S
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (w.reflected S t D K U C).orbit.orbitData S t D := by
  intro S t D
  simpa only [S,t,D,RegularWitness.reflected,RegularWitness.reserved,RegularWitness.calibrated,
    RegularWitness.withPartners,RegularWitness.withPrefix,RegularWitness.withMirror,
    RegularWitness.mirrorSeed,RegularWitness.withGramHeight,RegularWitness.orbit,
    OrbitWitness.orbitData,OrbitWitness.basicData,OrbitWitness.sourceShape,
    OrbitWitness.matrixData] using orbit

#print axioms reflected_caps
#print axioms split_caps
#print axioms reflected_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
