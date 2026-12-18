import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRetainedIsometries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSelfTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIdentityRows

/-! # Use a single compression model on both ordinary axes

The two measurements have zero sampled and translated errors. The
unitary bound uses only the retained compressions. Orthonormal
columns of the common input give the Gram test at the origin. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (permutation)
open GaussianMatrixEnergy (compressions orbitData retainedIsometries sampled_self retained_self
  orthonormal gram_of_translations compression_identity)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalMatrixAlgebra (identityMat)
open RationalProjectedEnergy.Regular (pointAction pointAction_origin)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep keep_zero)

variable (r : Request) (w : RegularWitness) (v : SeedPair) (W s : PTm 1)

def compressionModel (_ : Bool) := compressions (pointAction (permutation true))

def compressionArgs (_ : Bool) :=
  let e := querySpan r w.projection.span
  orbitData (identityMat e.N) W e.N s (pairT e.N e.args)

def compressionIsometries :=
  let e := querySpan r w.projection.span
  retainedIsometries (compressionModel true) keep s e.q e.p e.d e.f (compressionArgs r w W s true)
    (sampleParameters e e.q) (sampleParameters e e.p)

theorem measurements_of_compression (side : Bool)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] compressionIsometries r w W s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      gaussianMeasurements r w v W s compressionModel (compressionArgs r w W s) side := by
  let p := (onGroup r w).projection
  let e := p.span
  let L := v.extend e
  let K := (withSeeds r w L).projection
  let P := if side then K.first else K.second
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have ky := keep_zero (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f hp
  refine .andI (sampled_self _ _ _ _ _ _ _ _ _ _ _) (.andI (P.unitary_of_retained hq hp ky h) ?_)
  cases side
  · exact K.second.filtered_defectBounds hq hp ky (retained_self false _ _ _ _ _ _ _ _ _ _ _ _ _)
      (p.second.support_right v.Y v.k e.d e.f hq hp)
      (p.second.fromSeeds_central L.Y L.k e.d e.f hq hp)
      (p.second.fromSeeds_idempotent L.Y L.k e.d e.f hq hp)
  exact K.first.filtered_defectBounds hq hp ky (retained_self true _ _ _ _ _ _ _ _ _ _ _ _ _)
    (p.first.support_left v.W v.j e.d e.f hq hp)
    (p.first.fromSeeds_central L.W L.j e.d e.f hq hp)
    (p.first.fromSeeds_idempotent L.W L.j e.d e.f hq hp)

theorem gram_of_compression (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] orthonormal W (querySpan r w.projection.span).N s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      gaussianGramBounds r w v W s compressionModel (compressionArgs r w W s) := by
  let e := querySpan r w.projection.span
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have hu := pointAction_origin e.d e.f hq hp
  apply gram_of_retained r w v W s _ _ hN
  exact gram_of_translations hq hp hu (compression_identity hu h)
    (retained_self true _ _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms measurements_of_compression
#print axioms gram_of_compression

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
