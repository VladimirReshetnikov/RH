import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryComputedCosets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPaddedRank

/-! The coordinate construction supplies both matrix tests for each
ordinary query. What remains for this choice is the product comparison
on the computed radii and local corrections. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)

def SpreadRamifiedIndex.RegularWitness.paddedPrice (w : SpreadRamifiedIndex.RegularWitness)
    (S : Inputs) (t D : PTm 1) :=
  let z := w.padded S t D
  z.fixedProduct S t D (z.computedRadii S t D)

namespace OrdinaryInvolutionBounded

open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request)

def paddedTest :=
  let S := r.movingInputs
  (u.cosetProjection r).paddedPrice S (movingOrder r.tailOrder) (fieldDiscriminant S)

def paddedOrbit :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let z := (u.cosetProjection r).padded S t D
  let b := z.computedRadii S t D
  let U := z.linearBound S t D
  quotedOrbit r (z.pricedLinear S t D b U) (z.linearOrder S t D b U)

theorem check_padded_orbit (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.paddedTest r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (u.paddedOrbit r) := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let a := u.cosetProjection r
  let z := a.padded S t D
  have ho := u.coset_orbit_data r hN
  have data := (a.unit_orbit S t D).symm ▸ ho
  have base : [r.supplyGuard r.tailOrder] ⊢[PRAAx] z.orbit.orbitData S t D :=
    (a.unitFrame.decoded_orbit S t D).symm ▸ data
  have rank := a.padded_rank S t D ho (query_rank_bounds r a hN ho)
  have price := z.fixed_of_computed S t D rank h
  have tests := z.linear_of_fixed S t D _ (query_rank_bounds r z hN base).andE₂ price
  have fields := query_fields r (u.cosetSource r).data hN
  exact check_linear_table r a.unitFrame (z.computedRadii S t D) (z.linearBound S t D) hN
    fields.andE₁.andE₁ fields.andE₂.andE₁ data tests

def paddedAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] u.paddedTest R

theorem at_padded_orbit (y : PTm 1) (h : u.paddedAt y) :
    let R := (supplied y).actual cutoff y
    suppliedOrbit y (u.paddedOrbit R) :=
  u.check_padded_orbit _ (le_add_left _ _) h

#print axioms check_padded_orbit
#print axioms at_padded_orbit

end GaussianWitness

theorem rh_of_padded_cosets (u v : GaussianWitness)
    (h : u.paddedAt cutoff) (k : v.paddedAt (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_padded_orbit cutoff h) (v.at_padded_orbit (two*cutoff) k)

#print axioms rh_of_padded_cosets

end OrdinaryInvolutionBounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
