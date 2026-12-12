import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionOrbitEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStackComparison

/-! Apply the finite matrix comparison to ordinary RH. Each witness
still requires a derivation of the moment, determinant, lattice and
price estimates under its computed cofinal guard. Use zero for
both auxiliary gain terms and the optional main height. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalStackComparison (Stack checks)

structure StackWitness (y : PTm 1) where
  stack : Stack
  normData : TerminalOrbitCeiling.Data
  lattice : PTm 1
  logScale : PTm 1
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      checks r.movingInputs (movingOrder r.tailOrder) logScale stack normData lattice zero zero zero

def StackWitness.orbit {y : PTm 1} (a : StackWitness y) : OrbitWitness y where
  columns := a.stack.columns
  height := a.normData.height
  logScale := a.logScale
  mainHeight := zero
  gainPos := zero
  gainNeg := zero
  bounds := by
    let r := (ordinary y).actual cutoff y
    exact TerminalStackComparison.orbit r.movingInputs (movingOrder r.tailOrder)
      a.logScale a.stack a.normData a.lattice zero zero zero
      (r.cofinal_source r.tailOrder) (r.cofinal_large r.tailOrder) a.bounds

theorem rh_of_stack_comparisons (a : StackWitness cutoff) (b : StackWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_orbit_comparisons a.orbit b.orbit

#print axioms rh_of_stack_comparisons

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
