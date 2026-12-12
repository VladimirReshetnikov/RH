import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionScalarEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientComparison

/-! Conditional ordinary RH with a power-basis test at finite primes
and strict polynomial remainder bounds at infinity. The witnesses
contain no chosen lattices, solver samples or error matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalCoefficientComparison (checks scalar)

structure CoefficientWitness (y : PTm 1) where
  data : TerminalCoefficientComparison.Data
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      checks r.movingInputs (movingOrder r.tailOrder) data

theorem CoefficientWitness.estimate {y : PTm 1} (a : CoefficientWitness y) :
    scalarEstimate y a.data.logScale := by
  let r := (ordinary y).actual cutoff y
  exact scalar r.movingInputs (movingOrder r.tailOrder) a.data
    (r.cofinal_source r.tailOrder) (r.cofinal_large r.tailOrder) a.bounds

theorem rh_of_coefficients (a : CoefficientWitness cutoff) (b : CoefficientWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar11 _ _ a.estimate b.estimate

#print axioms rh_of_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
