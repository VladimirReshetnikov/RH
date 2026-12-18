import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularWitness

/-! # The two ordinary queries on the simultaneous residue groups

Use the moduli from the prime window, the matrix size of the two
scans and the full place count. Compute both projectors before
running the determinant construction. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular (Span)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelModulus (progressionModulus)
open RHEndpointUnit (cutoff)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open SpreadRamifiedIndex (RegularWitness)

variable (r : Request) (w : RegularWitness)

def querySpan (a : Span 1) : Span 1 :=
  let s := r.movingInputs
  let n := cutoffCoordinate
  let t := movingOrder r.tailOrder
  let b := cofinalBase s n t
  let M := progressionModulus s.leftModulus s.twist n
  let W := windowWidth s n t
  { a with
    q := first s.twist M b W
    p := second s.twist M b W
    d := sourceRank n + (two*rank (nearRank n)+one)
    f := fullCount (num 18480) n }

def onGroup : RegularWitness :=
  { w with projection := { w.projection with span := querySpan r w.projection.span } }

def projected : RegularWitness :=
  let a := onGroup r w
  { a with projection := a.projection.fromKernels }

def assemblyTests :=
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant s
  let v := projected r w
  v.projection.diagonal s t ⋏ v.sourceTests s t D ⋏ v.determinantTests s t D

def regularTests :=
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  let a := (onGroup r w).projection
  a.coefficients s t ⋏ a.models s t ⋏ assemblyTests r w

def regularOrbit :=
  (projected r w).assembled r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)

theorem orbit_of_moments (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (moments : [r.supplyGuard r.tailOrder] ⊢[PRAAx] (projected r w).projection.moments
      r.movingInputs (movingOrder r.tailOrder))
    (rest : [r.supplyGuard r.tailOrder] ⊢[PRAAx] assemblyTests r w) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (regularOrbit r w) := by
  let a := (onGroup r w).projection
  have fields := fields_of_supply r r.tailOrder hN
  have hq : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two a.span.q := fields.andE₁.andE₁
  have hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two a.span.p := fields.andE₂.andE₁
  have disc := field_of_supply r r.tailOrder hN
  dsimp only [assemblyTests] at rest
  ipra_rcases rest as ⟨diag,src,det⟩
  exact (projected r w).checked _ _ _ (query_modulus r) (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ (.andI disc.andE₁ disc.andE₂.andE₁)
    hq hp moments diag src det

theorem orbit_of_regular (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] regularTests r w) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (regularOrbit r w) := by
  let a := (onGroup r w).projection
  have fields := fields_of_supply r r.tailOrder hN
  have hq : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two a.span.q := fields.andE₁.andE₁
  have hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two a.span.p := fields.andE₂.andE₁
  dsimp only [regularTests] at h
  ipra_rcases h as ⟨coeff,models,rest⟩
  exact orbit_of_moments r w hN (a.moments_of_coefficients _ _ hq hp coeff models) rest

def suppliedRegular (y : PTm 1) (v : RegularWitness) : Prop :=
  let a := (supplied y).actual cutoff y
  [a.supplyGuard a.tailOrder] ⊢[PRAAx] regularTests a v

theorem rh_of_regular (a b : RegularWitness)
    (h : suppliedRegular cutoff a) (k : suppliedRegular (two*cutoff) b) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits (regularOrbit ((supplied cutoff).actual cutoff cutoff) a)
    (regularOrbit ((supplied (two*cutoff)).actual cutoff (two*cutoff)) b)
    (orbit_of_regular _ a (le_add_left _ _) h) (orbit_of_regular _ b (le_add_left _ _) k)

#print axioms orbit_of_moments
#print axioms orbit_of_regular
#print axioms rh_of_regular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
