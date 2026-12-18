import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalModels

/-! # The ordinary moments with numerical defect bounds

Only the two weighted errors and the Gram error need to be small.
This form of the test allows rational approximations to rotations
without demanding exact multiplication of the approximating matrices.
The character may still be computed on the identity slice. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalProjectedEnergy (gramOp nearIdentity)
open RationalProjectedEnergy.Regular (Span)
open RationalSymmetricFactorization (symmetric positivePivots)
open RHEndpointUnit (cutoff)
open SpreadRamifiedIndex (RegularWitness)
open TerminalJoinNearBound (base)

variable (r : Request) (w : RegularWitness) (v : SeedPair)
  (reference : Bool) (a : PTm 1)

def weightedModels :=
  let p := (onGroup r w).projection
  let e := p.span
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  let K := (withSeeds r w (v.extend e)).projection
  symmetric p.H p.width ⋏ positivePivots p.H p.width ⋏
    nearIdentity (gramOp e.metric p.H p.normalized e.target p.width) p.width b ⋏
    localTrace r w p.first false reference a ⋏ localTrace r w p.second true reference a ⋏
    K.first.weightedError Span.actions e.metric p.H p.normalized e.target p.width b e.N e.actionCode ⋏
    K.second.weightedError Span.actions e.metric p.H p.normalized e.target p.width b e.N e.actionCode

theorem moments_of_weighted (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hr : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] weightedModels r w v reference a) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (projected r (localWitness r w v)).projection.moments
      r.movingInputs (movingOrder r.tailOrder) := by
  let p := (onGroup r w).projection
  let e := p.span
  let K := v.extend e
  let P := (onGroup r (localWitness r w v)).projection
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  ipra_rcases e.laws hq hp as ⟨_,_,_,iso,act⟩
  dsimp only [weightedModels] at h
  ipra_rcases h as ⟨hs,piv,near,left,right,errL,errR⟩
  have sl := p.first.support_left v.W v.j e.d e.f hq hp
  have sr := p.second.support_right v.Y v.k e.d e.f hq hp
  have one := p.first.weighted_from_seeds K.W K.j hq hp sl
    (local_character r w p.first false reference a hN left) errL
  have two := p.second.weighted_from_seeds K.Y K.k hq hp sr
    (local_character r w p.second true reference a hN right) errR
  have c := coefficients_of_local_ranks r w v hN hr
  have first := P.first.kernel_of_weighted hq hp iso act c.andE₁ one
  have second := P.second.kernel_of_weighted hq hp iso act c.andE₂ two
  exact .andI hs (.andI piv (.andI first.andE₁ (.andI second.andE₁
    (.andI first.andE₂ (.andI second.andE₂ near)))))

/-- One query, including the two independent single-prime seed matrices. -/
structure WeightedWitness where
  data : RegularWitness
  seeds : SeedPair
  reference : Bool
  clock : PTm 1

namespace WeightedWitness

variable (u : WeightedWitness)

def model := localWitness r u.data u.seeds

def tests :=
  localRanks r u.data u.seeds ⋏ weightedModels r u.data u.seeds u.reference u.clock ⋏
    assemblyTests r (u.model r)

theorem orbit (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.tests r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (regularOrbit r (u.model r)) :=
  orbit_of_moments r (u.model r) hN
    (moments_of_weighted r u.data u.seeds u.reference u.clock hN h.andE₁ h.andE₂.andE₁)
    h.andE₂.andE₂

def atCutoff (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] u.tests R

end WeightedWitness

theorem rh_of_weighted (u v : WeightedWitness)
    (h : u.atCutoff cutoff) (k : v.atCutoff (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  let R := (supplied cutoff).actual cutoff cutoff
  let S := (supplied (two*cutoff)).actual cutoff (two*cutoff)
  exact rh_of_supplied_orbits (regularOrbit R (u.model R)) (regularOrbit S (v.model S))
    (u.orbit R (le_add_left _ _) h) (v.orbit S (le_add_left _ _) k)

#print axioms moments_of_weighted
#print axioms WeightedWitness.orbit
#print axioms rh_of_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
