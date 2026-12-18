import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRadii

/-! # The two ordinary requests with computed cosets and prices

The user of this criterion supplies the field and reference estimates,
two positive fractions for the sampled bounds, and the product test.
Neither the support mask nor any of the four rates is a parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 41000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open RHEndpointUnit (cutoff)
open TerminalRateAccount (Radii)

namespace GaussianWitness

variable (u : GaussianWitness) (b : Radii) (U C y : PTm 1)

def reflectedPriceTestsAt : Prop :=
  let r := (supplied y).actual cutoff y
  [r.supplyGuard r.tailOrder] ⊢[PRAAx] reflectedPriceTests r (u.cosetProjection r) b U C

theorem at_priced_cosets (h : u.reflectedPriceTestsAt b U C y) :
    let r := (supplied y).actual cutoff y
    suppliedOrbit y (pricedOrbit r (u.cosetProjection r) b U C) := by
  intro r
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N := le_add_left _ _
  have fields := query_fields r (u.cosetSource r).data hN
  exact check_priced_orbit r (u.cosetProjection r) b U C hN fields.andE₁.andE₁ fields.andE₂.andE₁
    (u.coset_orbit_data r hN) h

#print axioms at_priced_cosets

end GaussianWitness

theorem rh_of_priced_cosets (u v : GaussianWitness) (a b : Radii) (U V C E : PTm 1)
    (h : u.reflectedPriceTestsAt a U C cutoff) (k : v.reflectedPriceTestsAt b V E (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_priced_cosets a U C cutoff h)
    (v.at_priced_cosets b V E (two*cutoff) k)

#print axioms rh_of_priced_cosets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
