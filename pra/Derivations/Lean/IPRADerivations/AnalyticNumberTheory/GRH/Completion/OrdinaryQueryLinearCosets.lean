import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBoundedInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearRadii

/-! # A rational frame criterion for the two ordinary requests

The field polynomial, generator label, addresses, conjugate dictionary,
source projection and logarithm precision are computed here. The two
sampled norm bounds, the Gram floor and the price remain estimates
on the chosen matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalRateAccount (Radii)
open TerminalRateClearing (exact_scale)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request) (b : Radii) (U : PTm 1)

def linearSource :=
  let S := r.movingInputs
  (u.cosetProjection r).decoded S (movingOrder r.tailOrder) (fieldDiscriminant S)

def linearOrbit :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let w := u.linearSource r
  quotedOrbit r (w.pricedLinear S t D b U) (w.linearOrder S t D b U)

def linearTests :=
  let S := r.movingInputs
  (u.linearSource r).linearEstimates S (movingOrder r.tailOrder) (fieldDiscriminant S) b U

theorem check_linear_orbit (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.linearTests r b U) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (u.linearOrbit r b U) := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let w := u.linearSource r
  let k := w.linearOrder S t D b U
  let v := w.withRadii S t b k
  have orbit := u.coset_orbit_data r hN
  have base : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.orbit.orbitData S t D :=
    ((u.cosetProjection r).decoded_orbit S t D).symm ▸ orbit
  have source : [r.supplyGuard r.tailOrder] ⊢[PRAAx] (v.linearFrame S t D U).orbit.orbitData S t D :=
    (v.linear_orbit S t D U).symm ▸ ((w.radii_orbit S t D b k).symm ▸ base)
  have addr := (u.cosetProjection r).decoded_addresses S t D
    (query_rank_bounds r (u.cosetProjection r) hN orbit)
  have fields := query_fields r (u.cosetSource r).data hN
  have src := r.supply_sources r.tailOrder
  have hd := (exact_scale S cutoffCoordinate t w.M src.andE₁ src.andE₂
    Prf.hyp0.andE₁.andE₂ base.andE₁.andE₁).andE₁
  have hf := query_place_positive r hN
  rw [← query_modulus r] at hf
  have caps := w.linear_caps S t D b U fields.andE₁.andE₁ fields.andE₂.andE₁
    (query_rank_bounds r w hN base) addr hf hd h
  exact check_quoted_orbit r (v.linearFrame S t D U) k hN fields.andE₁.andE₁ fields.andE₂.andE₁
    source caps

def linearAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] u.linearTests R b U

theorem at_linear_orbit (y : PTm 1) (h : u.linearAt b U y) :
    let R := (supplied y).actual cutoff y
    suppliedOrbit y (u.linearOrbit R b U) :=
  u.check_linear_orbit _ b U (le_add_left _ _) h

#print axioms check_linear_orbit
#print axioms at_linear_orbit

end GaussianWitness

theorem rh_of_linear_cosets (u v : GaussianWitness) (a b : Radii) (U V : PTm 1)
    (h : u.linearAt a U cutoff) (k : v.linearAt b V (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_linear_orbit a U cutoff h) (v.at_linear_orbit b V (two*cutoff) k)

#print axioms rh_of_linear_cosets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
