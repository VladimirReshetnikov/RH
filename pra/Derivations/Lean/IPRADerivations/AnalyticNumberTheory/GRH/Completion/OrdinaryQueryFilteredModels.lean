import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFilteredPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalCharacter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselSamples

/-! # Ordinary moments from a single translation family

Use the same model table on the two factors. Restrict its character
to each coordinate separately and form the errors by filtering
the joint enumeration. The two coefficient families use independent
single-prime seeds. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalProjectedEnergy.Regular (Span)
open RationalSymmetricFactorization (symmetric positivePivots)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep params keep_zero test)
open TerminalJoinNearBound (base)

variable (r : Request) (w : RegularWitness) (v : SeedPair)
  (reference : Bool) (a : PTm 1)

def sampleParameters (e : Span 1) (p : PTm 1) :=
  params p (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f

def filteredWitness : RegularWitness :=
  let p := (onGroup r w).projection
  let e := p.span
  let x := sampleParameters e e.q
  let y := sampleParameters e e.p
  let D := p.first.filtered keep e.q e.p e.d e.f x y
  let K := v.extend e
  let first := D.sampledModel true Span.actions test K.W K.j e.metric p.H p.normalized e.target
    p.width e.N e.args e.actionCode y
  let second := D.sampledModel false Span.actions test K.Y K.k e.metric p.H p.normalized e.target
    p.width e.N e.args e.actionCode x
  { w with projection := { p with first, second } }

def filteredModels :=
  let p := (onGroup r w).projection
  let e := p.span
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  symmetric p.H p.width ⋏ positivePivots p.H p.width ⋏
    localTrace r w p.first false reference a ⋏ localTrace r w p.first true reference a ⋏
    p.first.pairTests Span.actions keep e.q e.p e.d e.f e.metric p.H p.normalized e.target p.width b
      e.actionCode (sampleParameters e e.q) (sampleParameters e e.p)

theorem models_of_filtered (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] filteredModels r w reference a) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (filteredWitness r w v).projection.models
      r.movingInputs (movingOrder r.tailOrder) := by
  let p := (onGroup r w).projection
  let e := p.span
  let D := p.first.filtered keep e.q e.p e.d e.f (sampleParameters e e.q) (sampleParameters e e.p)
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  ipra_rcases e.laws hq hp as ⟨_,gs,gp,iso,act⟩
  dsimp only [filteredModels] at h
  ipra_rcases h as ⟨hs,hpiv,left,right,pair⟩
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  have samples := p.first.sample_pair hq hp (keep_zero ρ k e.f hq) (keep_zero ρ k e.f hp)
    gs gp hs hpiv iso act pair
  have one := D.sample_left v.W v.j hq hp act
    (local_character r w p.first false reference a hN left) samples.andE₁
  have two := D.sample_right v.Y v.k hq hp act
    (local_character r w p.first true reference a hN right) samples.andE₂
  exact .andI hs (.andI hpiv (.andI one.andE₁ (.andI two.andE₁ one.andE₂)))

theorem moments_of_filtered (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hr : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] filteredModels r w reference a) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (projected r (filteredWitness r w v)).projection.moments
      r.movingInputs (movingOrder r.tailOrder) := by
  have fields := query_fields r w hN
  exact (filteredWitness r w v).projection.moments_of_coefficients _ _
    fields.andE₁.andE₁ fields.andE₂.andE₁ (coefficients_of_local_ranks r w v hN hr)
    (models_of_filtered r w v reference a hN h)

#print axioms models_of_filtered
#print axioms moments_of_filtered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
