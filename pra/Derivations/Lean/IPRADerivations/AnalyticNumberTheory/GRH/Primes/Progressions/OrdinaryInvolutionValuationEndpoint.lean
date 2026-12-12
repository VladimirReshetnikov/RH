import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionColumnEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalValuationComparison

/-! Ordinary RH from two finite comparisons with a computed
annihilator. The same unscaled polynomial is used at all primes
for each cutoff, with no user-supplied local programs. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

structure ValuationWitness (y : PTm 1) where
  data : TerminalValuationComparison.Data
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      TerminalValuationComparison.checks r.movingInputs (movingOrder r.tailOrder) data

def ValuationWitness.columns {y : PTm 1} (a : ValuationWitness y) : ColumnWitness y :=
  let r := (ordinary y).actual cutoff y
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  ⟨TerminalValuationComparison.columns S t a.data,
    TerminalValuationComparison.at_columns S t a.data a.bounds⟩

theorem rh_of_valuations (a : ValuationWitness cutoff) (b : ValuationWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_columns a.columns b.columns

#print axioms rh_of_valuations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
