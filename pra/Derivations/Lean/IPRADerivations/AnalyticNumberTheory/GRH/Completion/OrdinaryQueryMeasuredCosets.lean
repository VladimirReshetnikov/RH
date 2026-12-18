import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredChecks

/-! # Ordinary queries with the measured unit packets

It suffices to price the measured Gram determinant together with the
rounded source product. The coset orbit supplies all other data. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request)

def measuredTest :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let a := (u.cosetProjection r).orbit
  a.directVolumeTest S t D (a.sourceVolume S t D)

def measuredOrbit :=
  let S := r.movingInputs
  (u.cosetProjection r).orbit.directFinal S (movingOrder r.tailOrder) (fieldDiscriminant S)

theorem check_measured_orbit (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.measuredTest r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (u.measuredOrbit r) := by
  let a := u.cosetProjection r
  have orbit := u.coset_orbit_data r hN
  have rank := query_rank_bounds r a hN orbit
  have disc := field_of_supply r r.tailOrder hN
  exact a.direct_checked _ _ _ (query_modulus r) (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ (.andI disc.andE₁ disc.andE₂.andE₁) orbit
    (a.orbit.direct_product_of_source _ _ _ rank h)

def measuredAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] u.measuredTest R

theorem at_measured_orbit (y : PTm 1) (h : u.measuredAt y) :
    let R := (supplied y).actual cutoff y
    suppliedOrbit y (u.measuredOrbit R) :=
  u.check_measured_orbit _ (le_add_left _ _) h

#print axioms check_measured_orbit
#print axioms at_measured_orbit

end GaussianWitness

theorem rh_of_measured_cosets (u v : GaussianWitness)
    (h : u.measuredAt cutoff) (k : v.measuredAt (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_measured_orbit cutoff h) (v.at_measured_orbit (two*cutoff) k)

#print axioms rh_of_measured_cosets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
