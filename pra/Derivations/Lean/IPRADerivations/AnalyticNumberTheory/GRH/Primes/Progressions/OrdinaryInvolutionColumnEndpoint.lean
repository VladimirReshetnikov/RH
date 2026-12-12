import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionScalarEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalColumnComparison

/-! Ordinary RH from two guarded column comparisons. Each uses the
same two-level estimates and can choose the local integrality test
separately for each prime. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalColumnComparison (checks scalar)

structure ColumnWitness (y : PTm 1) where
  data : TerminalColumnComparison.Data
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      checks r.movingInputs (movingOrder r.tailOrder) data

theorem ColumnWitness.estimate {y : PTm 1} (a : ColumnWitness y) :
    scalarEstimate y a.data.logScale := by
  let r := (ordinary y).actual cutoff y
  exact scalar r.movingInputs (movingOrder r.tailOrder) a.data
    (r.cofinal_source r.tailOrder) (r.cofinal_large r.tailOrder) a.bounds

theorem rh_of_columns (a : ColumnWitness cutoff) (b : ColumnWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar11 _ _ a.estimate b.estimate

#print axioms rh_of_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
