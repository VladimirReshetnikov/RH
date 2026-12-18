import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGaussianTrace

/-! # Ordinary RH from a Gaussian source and two families of rotations

One comparison of columns gives the Gram operator, all translates
for the two sampled estimates, and the change of coordinates for
the orbit sum. The rank in that sum belongs to the final projection
after installing the seeds and the two kernels. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular (gaussianBound)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open SpreadRamifiedIndex (RegularWitness)
open TerminalJoinNearBound (base)

structure GaussianWitness where
  data : RegularWitness
  seeds : SeedPair
  reference : Bool
  clock : PTm 1
  W : PTm 1
  s : PTm 1
  models : Bool → PTm 2
  args : Bool → PTm 1

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request)

def weighted : WeightedWitness :=
  ⟨(u.data.gaussianModels u.s u.models u.args).gaussian u.s, u.seeds, u.reference, u.clock⟩

def tests :=
  let p := (onGroup r u.weighted.data).projection
  let e := p.span
  let g := projected r (u.weighted.model r)
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  localRanks r u.data u.seeds ⋏
    e.reads p.normalized u.W u.s ⋏
    gaussianTests r u.data u.seeds u.reference u.clock u.W u.s u.models u.args ⋏
    gaussianBound u.W e.N u.s g.projection.columns (base S cutoffCoordinate t) e.args ⋏
    g.sourceTests S t D ⋏ g.determinantTests S t D

theorem weighted_tests (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.tests r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.weighted.tests r := by
  dsimp only [tests] at h
  ipra_rcases h as ⟨ranks,cols,models,bound,rest⟩
  let p := (onGroup r u.weighted.data).projection
  have fields := query_fields r u.weighted.data hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have comparisons := p.span.gaussian_compressions hq hp cols
  have rows := rows_of_gaussian r (u.data.gaussianModels u.s u.models u.args) u.seeds
    u.reference u.clock u.W u.s u.models u.args hN comparisons.andE₁ comparisons.andE₂
    (rows_of_models r u.data u.seeds u.reference u.clock u.W u.s u.models u.args
      (models_of_gaussian r u.data u.seeds u.reference u.clock u.W u.s u.models u.args models))
  refine u.weighted.of_rotation_rows r hN ranks rows (.andI ?_ rest)
  exact p.span.gaussian_orbit hq hp cols bound

def atCutoff (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] u.tests R

#print axioms weighted_tests

end GaussianWitness

theorem rh_of_gaussian (u v : GaussianWitness)
    (h : u.atCutoff cutoff) (k : v.atCutoff (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_weighted u.weighted v.weighted
    (u.weighted_tests ((supplied cutoff).actual cutoff cutoff) (le_add_left _ _) h)
    (v.weighted_tests ((supplied (two*cutoff)).actual cutoff (two*cutoff)) (le_add_left _ _) k)

#print axioms rh_of_gaussian

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
