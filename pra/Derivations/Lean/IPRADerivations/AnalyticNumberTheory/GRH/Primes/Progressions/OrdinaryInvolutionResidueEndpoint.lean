import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionScalarEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalResidueComparison

/-! Ordinary RH from two residue comparisons. Each comparison uses
one character calculation on the product of the level groups and
a single determinant with prime-dependent index bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalResidueComparison (checks scalar)

structure ResidueWitness (y : PTm 1) where
  data : TerminalResidueComparison.Data
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      checks r.movingInputs (movingOrder r.tailOrder) data

theorem ResidueWitness.estimate {y : PTm 1} (a : ResidueWitness y) :
    scalarEstimate y a.data.logScale := by
  let r := (ordinary y).actual cutoff y
  exact scalar r.movingInputs (movingOrder r.tailOrder) a.data
    (r.cofinal_source r.tailOrder) (r.cofinal_large r.tailOrder) a.bounds

theorem rh_of_residues (a : ResidueWitness cutoff) (b : ResidueWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar11 _ _ a.estimate b.estimate

#print axioms rh_of_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
