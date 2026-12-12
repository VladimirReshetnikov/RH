import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionScalarEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalOrbitComparison

/-! Apply the greedy selection and signed height criterion to the
two ordinary queries. All proofs in a witness are under the computed
cofinal guard for that query, with the cutoff in the first coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalOrbitComparison (Columns Height checks)

structure OrbitWitness (y : PTm 1) where
  columns : Columns
  height : Height
  logScale : PTm 1
  mainHeight : PTm 1
  gainPos : PTm 1
  gainNeg : PTm 1
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      checks r.movingInputs (movingOrder r.tailOrder) logScale columns height mainHeight gainPos gainNeg

theorem OrbitWitness.estimate {y : PTm 1} (a : OrbitWitness y) :
    scalarEstimate y a.logScale := by
  let r := (ordinary y).actual cutoff y
  exact TerminalOrbitComparison.scalar r.movingInputs (movingOrder r.tailOrder)
    a.logScale a.columns a.height a.mainHeight a.gainPos a.gainNeg
    (r.cofinal_source r.tailOrder) (r.cofinal_large r.tailOrder) a.bounds

theorem rh_of_orbit_comparisons (a : OrbitWitness cutoff) (b : OrbitWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar11 a.logScale b.logScale a.estimate b.estimate

#print axioms rh_of_orbit_comparisons

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
