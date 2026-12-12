import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionProjectorEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRationalComparison

/-! Conditional ordinary RH from the action, the two moments,
the polynomial comparison, the original weighted prime sums
and the local lattice tests at the two ordinary queries. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalRationalComparison (checks comparison)

structure RationalWitness (y : PTm 1) where
  data : TerminalRationalComparison.Data
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      checks r.movingInputs (movingOrder r.tailOrder) data

def RationalWitness.projector {y : PTm 1} (a : RationalWitness y) : ProjectorWitness y where
  stack := a.data.action.stack
  normData := a.data.model.norm
  lattice := a.data.lattice
  logScale := a.data.logScale
  bounds := by
    let r := (ordinary y).actual cutoff y
    exact comparison r.movingInputs (movingOrder r.tailOrder) a.data a.bounds

theorem rh_of_rational_comparisons (a : RationalWitness cutoff) (b : RationalWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_projector_comparisons a.projector b.projector

#print axioms rh_of_rational_comparisons

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
