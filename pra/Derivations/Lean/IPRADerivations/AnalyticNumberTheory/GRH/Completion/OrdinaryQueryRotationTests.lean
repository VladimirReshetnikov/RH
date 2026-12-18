import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFilteredModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryWeightedModels

/-! # Ordinary projection moments using approximate rotations

Use the filtered ranks for the two cuts of the defect. Both cuts
use the same sample positions, and the first also supplies the
Gram estimate. All comparison matrices are the model evaluated
at the actual sample positions. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (factorModulus)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalMatrixFamilies (mass)
open RationalProjectedEnergy.Regular (Span)
open RationalSymmetricFactorization (symmetric positivePivots)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep keep_zero test)
open TerminalJoinNearBound (base)

variable (r : Request) (w : RegularWitness) (v : SeedPair)

def rotations (side : Bool) :=
  let p := (onGroup r w).projection
  let e := p.span
  let K := (withSeeds r w (v.extend e)).projection
  let D := if side then K.first else K.second
  let u := sampleParameters e e.q
  let y := sampleParameters e e.p
  let F := D.filtered keep e.q e.p e.d e.f u y
  F.sampled side Span.actions test e.metric p.H p.normalized e.target p.width e.actionCode e.args
    (factorModulus side u y)

def rawMass (side : Bool) :=
  let p := (onGroup r w).projection
  let D := rotations r w v side
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  rationalLE (multiply (natCode (pw b (num 30))) (mass D.error p.H p.H p.width p.span.N D.errorArg))
    (natCode (D.subgroupSize*p.width))

theorem budget_of_mass (side : Bool) (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] rawMass r w v side) :
    let p := (onGroup r w).projection
    let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (rotations r w v side).sampleBudget p.H p.width b p.span.N := by
  intro p b
  let e := p.span
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have q := Simultaneous.Samples.size_pos e.d e.f hq (keep_zero ρ k e.f hq)
  have t := Simultaneous.Samples.size_pos e.d e.f hp (keep_zero ρ k e.f hp)
  exact .andI (Common.one_le_mul _ _ q t)
    (.andI (Simultaneous.Samples.embedding (sampleParameters e e.q) hq hp t) h)

variable (reference : Bool) (a : PTm 1)

def rotationTests :=
  let p := (onGroup r w).projection
  let e := p.span
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  let D := rotations r w v true
  let J := rotations r w v false
  symmetric p.H p.width ⋏ positivePivots p.H p.width ⋏
    localTrace r w p.first false reference a ⋏ localTrace r w p.second true reference a ⋏
    rawMass r w v true ⋏ rawMass r w v false ⋏
    D.gramCost e.metric p.H p.normalized e.target p.width b e.N ⋏
    D.defectCost Span.actions e.metric p.H p.normalized e.target p.width b e.N e.args e.actionCode ⋏
    J.defectCost Span.actions e.metric p.H p.normalized e.target p.width b e.N e.args e.actionCode

theorem weighted_of_rotations (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hr : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] rotationTests r w v reference a) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] weightedModels r w v reference a := by
  let p := (onGroup r w).projection
  let t := movingOrder r.tailOrder
  let b := base r.movingInputs cutoffCoordinate t
  have src := r.supply_sources r.tailOrder
  have big := (SpreadRamifiedOrbit.numerical_bounds r.movingInputs cutoffCoordinate t
    src.andE₁ src.andE₂ (r.supply_large r.tailOrder)).andE₁
  have hb : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two b := le_trans (by ipra_le!) big
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have gs := (p.span.laws hq hp).andE₂.andE₁
  have c := coefficients_of_local_ranks r w v hN hr
  dsimp only [rotationTests] at h
  ipra_rcases h as ⟨hs,piv,tq,tp,mq,mp,gram,cq,cp⟩
  have left := budget_of_mass r w v true hN mq
  have right := budget_of_mass r w v false hN mp
  let D := rotations r w v true
  let J := rotations r w v false
  have near := D.gram_of_cost gs hs piv hb left gram
  have errL := D.error_of_cost hq hp hs piv hb c.andE₁ left cq
  have errR := J.error_of_cost hq hp hs piv hb c.andE₂ right cp
  exact .andI hs (.andI piv (.andI near (.andI tq (.andI tp (.andI errL errR)))))

theorem WeightedWitness.of_rotations (u : WeightedWitness)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hr : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r u.data u.seeds)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] rotationTests r u.data u.seeds u.reference u.clock)
    (rest : [r.supplyGuard r.tailOrder] ⊢[PRAAx] assemblyTests r (u.model r)) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.tests r :=
  .andI hr (.andI (weighted_of_rotations r u.data u.seeds u.reference u.clock hN hr h) rest)

#print axioms WeightedWitness.of_rotations
#print axioms budget_of_mass
#print axioms weighted_of_rotations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
