import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDefaultGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseTable

/-! # An arithmetic sufficient condition at the two ordinary queries

The grid and the phase permutation are fixed. They enter the remaining
prime comparison only through its mesh and horizon. The parameter M
chooses the precision of the original logarithm, starting at one. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open GaussianWitness (forGrid gridSchedule)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open SpreadSplit.Bessel.Rows (Labels)
open TerminalRateAccount (remainderAt)

def phaseSchedule (M : PTm 1) (r : Request) :=
  gridSchedule M r Labels.order ((forGrid M).phaseArgs r)

def primeComparison (M : PTm 1) (r : Request) :=
  let S := r.movingInputs
  let c := phaseSchedule M r
  remainderAt S (movingOrder r.tailOrder) (succ M) (fieldDiscriminant S) c.mesh c.horizon

def phaseEstimate (M y : PTm 1) : Prop :=
  let r := (supplied y).actual cutoff y
  [r.supplyGuard r.tailOrder] ⊢[PRAAx] primeComparison M r

theorem orbit_of_phase_estimate (M y : PTm 1) (h : phaseEstimate M y) :
    let r := (supplied y).actual cutoff y
    let u := forGrid M
    suppliedOrbit y (u.gridOrbit r (u.phaseTable r)) := by
  intro r u
  exact u.phase_orbit r (le_add_left _ _) h

theorem rh_of_phase_estimates {M N : PTm 1}
    (h : phaseEstimate M cutoff) (k : phaseEstimate N (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (orbit_of_phase_estimate M _ h) (orbit_of_phase_estimate N _ k)

#print axioms orbit_of_phase_estimate
#print axioms rh_of_phase_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
