import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFilteredGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAxisModel

/-! # Ordinary Gram comparison at retained ranks

No weighted error sum needs to be estimated for the Gram test.
On every sampled row the prescribed translation cancels and it
suffices to compare its action on the compressed identity with
the compression of the corresponding permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (permutation)
open GaussianMatrixEnergy (retainedGram)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalProjectedEnergy.Regular (pointAction)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep keep_zero)
open TerminalJoinNearBound (base)

variable (r : Request) (w : RegularWitness) (v : SeedPair) (W s : PTm 1)
  (T : Bool → PTm 2) (t : Bool → PTm 1)

def retainedGramTest :=
  let e := querySpan r w.projection.span
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  retainedGram (pointAction (permutation true)) (T true) keep W e.N s e.q e.p e.d e.f b
    (pairT e.N e.args) (t true) (sampleParameters e e.q) (sampleParameters e e.p)

theorem gram_of_retained (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] retainedGramTest r w W s T t) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianGramBounds r w v W s T t := by
  let e := querySpan r w.projection.span
  let P := (withSeeds r w (v.extend e)).projection.first
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have retained := keep_zero (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f hp
  exact P.filtered_gramBounds true hq hp retained h

#print axioms gram_of_retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
