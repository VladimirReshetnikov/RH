import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAdjustedOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompressionTrace

/-! # Construct the ordinary orbit with the compressed action as model

The two factor traces use only the real ambient kernel. The
stability check and the full orbit estimate refer to the same
source, with all coordinate seeds included at the two primes. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (columnGram stableTranslations)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalProjectedEnergy.Regular (ambientBound)
open SpreadSplit.Bessel.Rows (keep)
open TerminalJoinNearBound (base)
open SpreadRamifiedIndex (RegularWitness RegularProjection OrbitWitness)

variable (u : GaussianWitness) (r : Request)

def compressedInput : GaussianWitness :=
  let v := u.generated r
  { v with seeds := coordinateSeeds r u.data, models := compressionModel
           args := compressionArgs r v.data v.W v.s }

def compressedProjection := projected r ((u.compressedInput r).weighted.model r)

def compressionConditions (W : PTm 1) :=
  let e := querySpan r u.data.projection.span
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  columnGram W e.N u.s ⋏
    stableTranslations keep W u.s e.q e.p e.d e.f (sampleParameters e e.q) (sampleParameters e e.p) ⋏
    compressionSums r u.data u.reference u.clock W u.s ⋏ ambientBound W e.N u.s b e.args

private theorem source_unchanged :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let D := fieldDiscriminant S
    (u.compressedProjection r).sourceTests S t D =
      (projected r ((u.generated r).weighted.model r)).sourceTests S t D := by
  simp only [compressedProjection,compressedInput,projected,onGroup,WeightedWitness.model,localWitness,
    withSeeds,weighted,RegularWitness.gaussian,RegularProjection.gaussian,RegularWitness.gaussianModels,
    RegularWitness.sourceTests,
    RegularWitness.orbit,OrbitWitness.sourceShape,RegularProjection.maps,RegularProjection.fromKernels]

theorem orbit_of_compression (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.compressionConditions r (u.generated r).W) :
    let g := u.compressedProjection r
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] g.orbit.orbitData r.movingInputs (movingOrder r.tailOrder)
      (fieldDiscriminant r.movingInputs) := by
  intro g
  let v := u.compressedInput r
  let e := querySpan r u.data.projection.span
  have fields := query_fields r u.data hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  dsimp only [compressionConditions] at h
  ipra_rcases h as ⟨gram,stable,traces,moment⟩
  have tests := compressionTests_of_sums r v.data u.reference u.clock v.W v.s hN gram stable traces
  have models := tests_of_compression r v.data v.seeds u.reference u.clock v.W v.s hN tests
  have cols := e.reads_source u.data.projection.scale u.W u.s hq hp
  have bound := g.projection.span.gaussian_of_ambient g.projection.maps.projector
    hq hp (.eqRefl two) moment
  refine v.orbit_of_gaussian r hN (coordinate_ranks r u.data) cols models bound ?_
  change _ ⊢[PRAAx] (u.compressedProjection r).sourceTests _ _ _
  rw [source_unchanged]
  exact u.source_of_raw r hN raw

#print axioms orbit_of_compression

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
