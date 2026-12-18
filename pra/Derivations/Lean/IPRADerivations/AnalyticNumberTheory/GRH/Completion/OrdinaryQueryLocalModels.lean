import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalSeeds

/-! # Two single-prime models in the ordinary query

Use the lifted coefficient families, restrict the model matrices to
the corresponding single-prime subgroups and average the characters
by conjugation. Translation errors can still be estimated before
restricting the models. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (factor)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalProjectedEnergy.Regular (Span)
open RationalSymmetricFactorization (symmetric positivePivots)
open SpreadRamifiedIndex (RegularWitness)
open TerminalJoinNearBound (base)

variable (r : Request) (w : RegularWitness) (v : SeedPair)

def localWitness : RegularWitness :=
  let e := querySpan r w.projection.span
  let a := withSeeds r w (v.extend e)
  let p := a.projection
  { a with projection := { p with
      first := (p.first.onFiber (factor true) e.args zero p.width).withConjugation e.N e.args
      second := (p.second.onFiber (factor false) e.args zero p.width).withConjugation e.N e.args } }

def localModels :=
  let p := (onGroup r w).projection
  let e := p.span
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  let a := (withSeeds r w (v.extend e)).projection
  symmetric p.H p.width ⋏ positivePivots p.H p.width ⋏
  (p.first.onFiber (factor true) e.args zero p.width).characterTest p.width e.N e.args ⋏
  (p.second.onFiber (factor false) e.args zero p.width).characterTest p.width e.N e.args ⋏
  a.first.errorTests Span.actions e.metric p.H p.normalized e.target p.width b e.N e.args e.actionCode ⋏
  a.second.errorTests Span.actions e.metric p.H p.normalized e.target p.width b e.N e.args e.actionCode ⋏
  p.first.reference Span.actions e.metric p.H p.normalized e.target p.width e.actionCode

theorem models_of_local (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localModels r w v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (onGroup r (localWitness r w v)).projection.models
      r.movingInputs (movingOrder r.tailOrder) := by
  let p := (onGroup r w).projection
  let e := p.span
  let K := v.extend e
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  dsimp only [localModels] at h
  ipra_rcases h as ⟨hs,hpiv,left,right,errL,errR,ref⟩
  have sl := p.first.support_left v.W v.j e.d e.f hq hp
  have sr := p.second.support_right v.Y v.k e.d e.f hq hp
  exact .andI hs (.andI hpiv (.andI
    (p.first.fromSeeds_modelTests_onFiber K.W K.j (factor true) e.args zero hq hp sl left errL)
    (.andI (p.second.fromSeeds_modelTests_onFiber K.Y K.k (factor false) e.args zero hq hp sr right errR)
      ref)))

theorem moments_of_local (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (width : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localModels r w v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (projected r (localWitness r w v)).projection.moments
      r.movingInputs (movingOrder r.tailOrder) := by
  let a := (onGroup r (localWitness r w v)).projection
  have fields := query_fields r w hN
  exact a.moments_of_coefficients _ _ fields.andE₁.andE₁ fields.andE₂.andE₁
    (coefficients_of_local_ranks r w v hN width) (models_of_local r w v hN h)

#print axioms models_of_local
#print axioms moments_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
