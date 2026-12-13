import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRealization
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLocalScalar

/-! Existence of an iPRA proof from separate determinant samples in maximal consistent extensions. The two estimates share neither a choice function nor any of the numerical witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses Consistent close)
open TerminalLatticeSample (Realization)

def sampleExists (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ Ω : Set (Fm PTm 1), Maximal Consistent Ω → r.cofinalGuard r.tailOrder ∈ Ω →
    Nonempty (Realization r.movingInputs (movingOrder r.tailOrder) Ω)

theorem local_of_sample (y : PTm 1) (h : sampleExists y) : localEstimate y := by
  let r := (ordinary y).actual cutoff y
  let t := r.tailOrder
  intro Ω max guard
  have use : Uses Ω [r.cofinalGuard t] := by simp [Uses,guard,t,r]
  obtain ⟨w⟩ := h Ω max guard
  have sources := r.cofinal_source t
  exact w.local_estimate max (close max use sources.andE₁) (close max use sources.andE₂)
    (close max use (r.cofinal_large t))

theorem rh_of_samples (first : sampleExists cutoff) (second : sampleExists (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_local_scalars (local_of_sample _ first) (local_of_sample _ second)

#print axioms local_of_sample
#print axioms rh_of_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
