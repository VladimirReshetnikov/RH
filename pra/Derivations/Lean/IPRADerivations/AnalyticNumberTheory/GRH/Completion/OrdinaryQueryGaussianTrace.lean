import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGaussianModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGaussianTrace

/-! # Ordinary trace and residual tests before realification

Each prime level is read on the axis where the other factor is the
identity. The sampled character, unlike the reference, uses a
nonempty source to read its parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (gaussianTraceTest gaussian_reference_traces gaussian_sampled_traces)

variable {Γ : List (Fm PTm 1)} (r : Request) (w : RegularWitness) (v : SeedPair)
  (reference : Bool) (a W s : PTm 1) (T : Bool → PTm 2) (t : Bool → PTm 1)

def gaussianTraces :=
  let e := querySpan r w.projection.span
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  let traces := gaussianTraceTest false reference (T true) e.q e.p ρ k e.f s (t true) a ⋏
    gaussianTraceTest true reference (T false) e.q e.p ρ k e.f s (t false) a
  if reference then traces else le one (s*two) ⋏ traces

def gaussianTests :=
  gaussianTraces r w reference a s T t ⋏ gaussianMeasurements r w v W s T t true ⋏
    gaussianMeasurements r w v W s T t false ⋏ gaussianGramBounds r w v W s T t

theorem models_of_gaussian (h : Γ ⊢[PRAAx] gaussianTests r w v reference a W s T t) :
    Γ ⊢[PRAAx] gaussianModelTests r w v reference a W s T t := by
  cases reference
  · have hs := h.andE₁.andE₁
    have e := h.andE₁.andE₂
    exact .andI (.andI hs (gaussian_sampled_traces hs e.andE₁))
      (.andI (.andI hs (gaussian_sampled_traces hs e.andE₂)) h.andE₂)
  exact .andI (gaussian_reference_traces h.andE₁.andE₁)
    (.andI (gaussian_reference_traces h.andE₁.andE₂) h.andE₂)

#print axioms models_of_gaussian

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
