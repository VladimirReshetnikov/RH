import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationRowCosts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRotationTests

/-! # Ordinary rotation tests from row estimates

The positive part of a rotation loss is bounded by testing the
model at the sampled ranks. Only the first model is needed for
the Gram comparison, while each model has its own projected rows. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalProjectedEnergy.Regular (Span)
open RationalSymmetricFactorization (symmetric positivePivots)
open SpreadRamifiedIndex (RegularWitness)
open TerminalJoinNearBound (base)

variable (r : Request) (w : RegularWitness) (v : SeedPair) (reference : Bool) (a : PTm 1)

def rotationRowTests :=
  let p := (onGroup r w).projection
  let e := p.span
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  let D := rotations r w v true
  let J := rotations r w v false
  symmetric p.H p.width ⋏ positivePivots p.H p.width ⋏
    localTrace r w p.first false reference a ⋏ localTrace r w p.second true reference a ⋏
    rawMass r w v true ⋏ rawMass r w v false ⋏
    D.nearlyUnitary p.H p.width ⋏ J.nearlyUnitary p.H p.width ⋏
    D.gramRows e.metric p.H p.normalized e.target p.width b e.N ⋏
    D.defectRows Span.actions e.metric p.H p.normalized e.target p.width b e.N e.args e.actionCode ⋏
    J.defectRows Span.actions e.metric p.H p.normalized e.target p.width b e.N e.args e.actionCode

theorem rotations_of_rows (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hr : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] rotationRowTests r w v reference a) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] rotationTests r w v reference a := by
  let t := movingOrder r.tailOrder
  let b := base r.movingInputs cutoffCoordinate t
  have src := r.supply_sources r.tailOrder
  have big := (SpreadRamifiedOrbit.numerical_bounds r.movingInputs cutoffCoordinate t
    src.andE₁ src.andE₂ (r.supply_large r.tailOrder)).andE₁
  have hb : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two b := le_trans (by ipra_le!) big
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have c := coefficients_of_local_ranks r w v hN hr
  dsimp only [rotationRowTests] at h
  ipra_rcases h as ⟨hs,piv,tq,tp,mq,mp,uq,up,gram,cq,cp⟩
  have left := budget_of_mass r w v true hN mq
  have right := budget_of_mass r w v false hN mp
  let D := rotations r w v true
  let J := rotations r w v false
  have near := D.gramCost_of_rows hs piv hb left uq gram
  have errL := D.defectCost_of_rows hq hp hs piv hb c.andE₁ left uq cq
  have errR := J.defectCost_of_rows hq hp hs piv hb c.andE₂ right up cp
  exact .andI hs (.andI piv (.andI tq (.andI tp (.andI mq (.andI mp
    (.andI near (.andI errL errR)))))))

theorem weighted_of_rows (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hr : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] rotationRowTests r w v reference a) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] weightedModels r w v reference a :=
  weighted_of_rotations r w v reference a hN hr (rotations_of_rows r w v reference a hN hr h)

theorem WeightedWitness.of_rotation_rows (u : WeightedWitness)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hr : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r u.data u.seeds)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] rotationRowTests r u.data u.seeds u.reference u.clock)
    (rest : [r.supplyGuard r.tailOrder] ⊢[PRAAx] assemblyTests r (u.model r)) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.tests r :=
  u.of_rotations r hN hr (rotations_of_rows r u.data u.seeds u.reference u.clock hN hr h) rest

#print axioms rotations_of_rows
#print axioms weighted_of_rows
#print axioms WeightedWitness.of_rotation_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
