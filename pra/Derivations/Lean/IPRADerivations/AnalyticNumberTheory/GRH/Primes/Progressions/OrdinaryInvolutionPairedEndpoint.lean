import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionProjectorEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPairedComparison

/-! A sufficient pair of guarded derivations for ordinary RH. Each
input uses the full action, a rectangular compression and a pair
of polynomial tables. No projected history, separate determinant
matrix or chosen selected exponent appears in the data. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalPairedComparison (checks comparison)

structure PairedWitness (y : PTm 1) where
  data : TerminalPairedComparison.Data
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx]
      checks r.movingInputs (movingOrder r.tailOrder) data

def PairedWitness.projector {y : PTm 1} (a : PairedWitness y) : ProjectorWitness y where
  stack := a.data.full.action.stack
  normData := a.data.pair.model.norm
  lattice := a.data.lattice
  logScale := a.data.logScale
  bounds := by
    let r := (ordinary y).actual cutoff y
    exact comparison r.movingInputs (movingOrder r.tailOrder) a.data
      (r.cofinal_source r.tailOrder) (r.cofinal_large r.tailOrder) a.bounds

theorem rh_of_paired_comparisons (a : PairedWitness cutoff) (b : PairedWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_projector_comparisons a.projector b.projector

#print axioms rh_of_paired_comparisons

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
