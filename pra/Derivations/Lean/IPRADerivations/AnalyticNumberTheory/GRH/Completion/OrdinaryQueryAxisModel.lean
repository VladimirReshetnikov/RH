import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGaussianTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAxisModel

/-! # The two ordinary models with their traces installed

A cut is indexed by the factor fixed at the identity. Its trace is
read on the opposite factor. The only extra condition for the
sampled character is positivity of the source dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (axisData axisModel axisModel_traces)

def axisModels (reference : Bool) (T : Bool → PTm 2) (side : Bool) :=
  axisModel (!side) reference (T side)

def axisArgs (r : Request) (w : RegularWitness) (a s : PTm 1) (t : Bool → PTm 1) (side : Bool) :=
  let e := querySpan r w.projection.span
  axisData e.q e.p (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f s (t side) a

variable {Γ : List (Fm PTm 1)} (r : Request) (w : RegularWitness) (v : SeedPair)
  (reference : Bool) (a W s : PTm 1) (T : Bool → PTm 2) (t : Bool → PTm 1)

def axisTests :=
  let B := axisModels reference T
  let u := axisArgs r w a s t
  let measures := gaussianMeasurements r w v W s B u true ⋏
    gaussianMeasurements r w v W s B u false ⋏ gaussianGramBounds r w v W s B u
  if reference then measures else le one (s*two) ⋏ measures

theorem gaussian_of_axes (h : Γ ⊢[PRAAx] axisTests r w v reference a W s T t) :
    Γ ⊢[PRAAx] gaussianTests r w v reference a W s (axisModels reference T) (axisArgs r w a s t) := by
  let e := querySpan r w.projection.span
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  have q := axisModel_traces (Γ := Γ) false reference (T true) e.q e.p ρ k e.f s (t true) a
  have p := axisModel_traces (Γ := Γ) true reference (T false) e.q e.p ρ k e.f s (t false) a
  cases reference
  · exact .andI (.andI h.andE₁ (.andI q p)) h.andE₂
  exact .andI (.andI q p) h

#print axioms gaussian_of_axes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
