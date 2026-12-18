import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntegralPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntegralRate

/-! # A prescribed coset basis and a prime remainder suffice

Use the common denominator of the centered grid. Its logarithm and
the logarithm of the group order fit the ordinary clearing budget. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalCenteredFrame (gridDenominator)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open RHEndpointUnit (cutoff)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (upper)
open SpreadLinkChosenPrime (rank)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request) (A : PTm 1)

def gridDivisor :=
  let e := querySpan r u.data.projection.span
  let g := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  let R := pw e.q (pred (upper g k*e.f)) * pw e.p (pred (upper g k*e.f))
  gridDenominator e.q e.p R

def gridOrbit := u.denominatorOrbit r A (u.gridDivisor r)

theorem check_grid_orbit (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorTests r A (u.gridDivisor r))
    (rem : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorRemainder r A (u.gridDivisor r)) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (u.gridOrbit r A) :=
  u.check_denominator_orbit r A _ hN h
    (u.measured_of_denominator_remainder r A _ hN h (u.integer_rate r hN) rem)

def gridAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  let d := u.gridDivisor R
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] u.denominatorTests R A d ⋏ u.denominatorRemainder R A d

theorem supplied_grid (y : PTm 1) (h : u.gridAt A y) :
    let R := (supplied y).actual cutoff y
    suppliedOrbit y (u.gridOrbit R A) :=
  u.check_grid_orbit _ _ (le_add_left _ _) h.andE₁ h.andE₂

#print axioms check_grid_orbit
#print axioms supplied_grid

end GaussianWitness

theorem rh_of_grid_remainders (u v : GaussianWitness) (A B : PTm 1)
    (h : u.gridAt A cutoff) (k : v.gridAt B (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.supplied_grid A cutoff h) (v.supplied_grid B (two*cutoff) k)

#print axioms rh_of_grid_remainders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
