import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryQuotedOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCalibratedAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorReserve

/-! # Field and address tests for a calibrated ordinary query

The supply guard and orbit data already give the bounds on the
selected rank. Only the field and the addresses of the original
frame remain to be tested before calibration and scalar pricing. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadRamifiedIndex (RegularWitness OrbitWitness)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness
open TerminalLatticeSample (fieldInput)

variable (r : Request) (w : RegularWitness)

theorem query_rank_bounds
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (orbit : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)) :
    let k := w.orbit.selectedRank r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one k ⋏ le k w.orbit.frame.trace.columns := by
  have disc := field_of_supply r r.tailOrder hN
  exact w.orbit.rank_bounds _ _ _ (query_modulus r) (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ (.andI disc.andE₁ disc.andE₂.andE₁) orbit

theorem calibrated_input (U C K : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (orbit : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))
    (field : [r.supplyGuard r.tailOrder] ⊢[PRAAx] fieldInput w.orbit.profile w.frame.cut
      (w.orbit.selectedRank r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)))
    (addresses : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.originalAddresses r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let D := fieldDiscriminant S
    let o := ((w.calibrated S t D U C).uniformQuote S t D K).orbit
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] fieldInput o.profile o.frame.cut (o.selectedRank S t D) ⋏
      o.addressTests S t D := by
  intro S t D o
  have addr := w.calibrated_addresses S t D U C (query_rank_bounds r w hN orbit) addresses
  refine .andI ?_ ?_
  · simpa only [o,RegularWitness.uniformQuote,RegularWitness.calibrated,RegularWitness.withPrefix,
      RegularWitness.withMirror,RegularWitness.mirrorSeed,RegularWitness.withPartners,
      RegularWitness.withGramHeight,RegularWitness.orbit,OrbitWitness.profile,fieldInput,
      TerminalLatticeSample.fixed,TerminalCorrectedGram.Data.fieldTest,TerminalCorrectedGram.Data.F] using field
  simpa only [o,RegularWitness.uniformQuote,RegularWitness.orbit,OrbitWitness.addressTests,
    OrbitWitness.profile,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,OrbitWitness.selectedParam] using addr

theorem reflected_input (U C K : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (orbit : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))
    (field : [r.supplyGuard r.tailOrder] ⊢[PRAAx] fieldInput w.orbit.profile w.frame.cut
      (w.orbit.selectedRank r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)))
    (addresses : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.originalAddresses r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let D := fieldDiscriminant S
    let o := ((w.reflected S t D K U C).uniformQuote S t D K).orbit
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] fieldInput o.profile o.frame.cut (o.selectedRank S t D) ⋏
      o.addressTests S t D := by
  intro S t D o
  let b := w.reserved S t D K U C
  have base : [r.supplyGuard r.tailOrder] ⊢[PRAAx] b.orbit.orbitData S t D := by
    simpa only [b,S,t,D,RegularWitness.reserved,RegularWitness.orbit,OrbitWitness.orbitData,
      OrbitWitness.basicData,OrbitWitness.sourceShape,OrbitWitness.matrixData] using orbit
  have h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] b.originalAddresses S t D := by
    simpa only [b,S,t,D,RegularWitness.reserved,RegularWitness.originalAddresses,RegularWitness.orbit,
      OrbitWitness.profile,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,OrbitWitness.selectedParam]
      using addresses
  exact calibrated_input r b U C K hN base field h

#print axioms reflected_input
#print axioms query_rank_bounds
#print axioms calibrated_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
