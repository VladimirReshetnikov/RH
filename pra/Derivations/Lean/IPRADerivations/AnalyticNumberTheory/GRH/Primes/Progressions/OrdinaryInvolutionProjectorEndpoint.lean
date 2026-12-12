import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionOrbitEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalProjectorComparison

/-! Ordinary RH from the two guarded finite comparisons. The
translated matrices are restricted to the tensor basis. The
projected masses, ranks and price ceiling are computed terms.
The actual moment, determinant and lattice proofs remain inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalProjectorComparison (Stack Norm checks data)

structure ProjectorWitness (y : PTm 1) where
  stack : Stack
  normData : Norm
  lattice : PTm 1
  logScale : PTm 1
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      checks r.movingInputs (movingOrder r.tailOrder) logScale stack normData lattice

def ProjectorWitness.orbit {y : PTm 1} (a : ProjectorWitness y) : OrbitWitness y where
  columns := a.stack.columns
  height :=
    let r := (ordinary y).actual cutoff y
    (data r.movingInputs (movingOrder r.tailOrder) a.logScale a.stack a.normData).height
  logScale := a.logScale
  mainHeight := zero
  gainPos := zero
  gainNeg := zero
  bounds := by
    let r := (ordinary y).actual cutoff y
    exact TerminalProjectorComparison.orbit r.movingInputs (movingOrder r.tailOrder)
      a.logScale a.stack a.normData a.lattice
      (r.cofinal_source r.tailOrder) (r.cofinal_large r.tailOrder) a.bounds

theorem rh_of_projector_comparisons (a : ProjectorWitness cutoff) (b : ProjectorWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_orbit_comparisons a.orbit b.orbit

#print axioms rh_of_projector_comparisons

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
