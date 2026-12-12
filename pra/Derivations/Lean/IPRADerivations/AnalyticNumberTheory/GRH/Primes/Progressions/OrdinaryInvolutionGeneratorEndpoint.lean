import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionScalarEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorComparison

/-! Ordinary RH from a corrected determinant plan at each cutoff.
The cofinal guard supplies both source hypotheses and the cutoff bound.
Each plan may use its own generator, logarithm scale and local bases. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalGeneratorComparison (Plan)

structure GeneratorWitness (y : PTm 1) where
  plan : Plan
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      plan.requirements r.movingInputs (movingOrder r.tailOrder)

theorem GeneratorWitness.estimate {y : PTm 1} (a : GeneratorWitness y) :
    scalarEstimate y a.plan.logScale := by
  let r := (ordinary y).actual cutoff y
  exact a.plan.scalar r.movingInputs (movingOrder r.tailOrder)
    (r.cofinal_source r.tailOrder) (r.cofinal_large r.tailOrder) a.bounds

theorem rh_of_generators (a : GeneratorWitness cutoff) (b : GeneratorWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar11 _ _ a.estimate b.estimate

#print axioms GeneratorWitness.estimate
#print axioms rh_of_generators

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
