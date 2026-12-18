import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAdjustedSource

/-! # Adjust a regular witness after verifying its orbit

Apply the prime and determinant corrections directly to the regular
witness. The orbit data depend on the projection but are independent
of the filling, the prices and the computed comparison constants. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadRamifiedIndex (RegularWitness OrbitWitness)
open SpreadRamifiedIndex.RegularWitness (adjustedFrame computedConstants
  computedRatios withRatios)
open TerminalGainArchCofinal (level)

variable (r : Request) (w : RegularWitness) (N K : PTm 1)

def adjustedOrbit :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let p := (w.adjustedFrame S t D).priced S t D N K
  (p.computedConstants S t D N).assembled S t D

private theorem checked_of_determinant
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hq : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two w.projection.span.q)
    (hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two w.projection.span.p)
    (orbit : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))
    (det : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.determinantTests r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r
      (w.assembled r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)) := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  have src := r.supply_sources r.tailOrder
  have disc := field_of_supply r r.tailOrder hN
  have bounds := Prf.andI disc.andE₁ disc.andE₂.andE₁
  have frame := w.trace_of_tests S t D (query_modulus r) src
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ bounds hq hp orbit det.andE₁
  exact (w.prepared S t D).basis_checked S t D w.prices w.inverseWeight (query_modulus r) src
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ bounds (.andI orbit (.andI frame det.andE₂))

theorem check_adjusted_orbit {i k : PTm 1}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hq : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two w.projection.span.q)
    (hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two w.projection.span.p)
    (orbit : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))
    (live : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.liveFilling i k)
    (tests : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.adjustedTests r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs) N K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (adjustedOrbit r w N K) := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let a := w.adjustedFrame S t D
  let p := (a.priced S t D N K).computedConstants S t D N
  have src := r.supply_sources r.tailOrder
  have disc := field_of_supply r r.tailOrder hN
  have bounds := Prf.andI disc.andE₁ disc.andE₂.andE₁
  have ok := valid_source S t w.M (level S cutoffCoordinate t D) (query_modulus r)
    src Prf.hyp0.andE₁.andE₂ orbit.andE₁.andE₁
  have prices := w.priced_of_adjusted S t D N K ok live tests
  have det := a.determinant_of_priced S t D N K (query_modulus r) src
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ bounds orbit prices
  have same : p.orbit.orbitData S t D = w.orbit.orbitData S t D := by
    simp only [p,a,computedConstants,computedRatios,withRatios,OrbitWitness.withRatios,
      RegularWitness.priced,RegularWitness.exactMargins,RegularWitness.quoted,adjustedFrame,RegularWitness.orbit,OrbitWitness.orbitData,
      OrbitWitness.basicData,OrbitWitness.sourceShape,OrbitWitness.matrixData]
  have proj : p.projection = w.projection := rfl
  refine checked_of_determinant r p hN ?_ ?_ ?_ det
  · rw [proj]
    exact hq
  · rw [proj]
    exact hp
  rw [same]
  exact orbit

#print axioms check_adjusted_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
