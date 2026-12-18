import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRegular
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselSeeds

/-! # The discarded coefficient from the rank of the retained orbit

The group enumeration uses the source block first. The level count
uses the dual block first. They give the same matrix size. Neither
the level nor the place inequality is an input at a window prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args subst_total subst_args)
open FinalLevelPlaceCount (fullCount)
open GaussianRationalSyntheticBounds (subst_natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open Primes (prime)
open RationalArgmin (subst_rationalLE)
open RationalArithmetic (subst_multiply)
open RationalIndependentColumns (selectedRank subst_complement)
open RationalMatrixAlgebra (identityMat)
open RationalProjectedEnergy (ProjectionData)
open RationalProjectedEnergy.Regular (orbit subst_ideal subst_convolutionIdempotent subst_central)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadLinkFilling (interval)
open SpreadSingular (survivors)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (goodMass coefficients_of_seed_orbit)

variable (r : Request) (t : PTm 1)

def retainedRank (p q ℓ W j : PTm 1) :=
  let x := cutoffCoordinate
  let ρ := rank (nearRank x)
  let k := sourceRank x
  let M := rootModulus r.movingInputs x
  let f := fullCount (num 18480) x
  let d := dimension ρ k
  let N := total q ℓ d f
  let u := args q ℓ d f
  le (N*goodMass p ρ k f M)
    (survivors p d f * selectedRank (identityMat N) (orbit W N j u) N (j*N*N))

theorem coefficients_at_prime (D : ProjectionData 1) (W j : PTm 1) {q ℓ p : PTm 1}
    (hp : [r.supplyGuard t] ⊢[PRAAx] prime p)
    (hq : [r.supplyGuard t] ⊢[PRAAx] le two q) (hℓ : [r.supplyGuard t] ⊢[PRAAx] le two ℓ)
    (window : [r.supplyGuard t] ⊢[PRAAx] interval (cofinalBase r.movingInputs cutoffCoordinate
      (movingOrder t)) p)
    (width : [r.supplyGuard t] ⊢[PRAAx] retainedRank r p q ℓ W j) :
    let x := cutoffCoordinate
    let b := cofinalBase r.movingInputs x (movingOrder t)
    let d := sourceRank x + (two*rank (nearRank x)+one)
    let f := fullCount (num 18480) x
    let N := total q ℓ d f
    let u := args q ℓ d f
    [r.supplyGuard t] ⊢[PRAAx] (D.fromSeeds W j N u).coefficientTests N u b := by
  intro x b d f N u
  have level := bessel_level_of_supply r t window.andE₁
  have places := places_of_supply r t window.andE₂
  ipra_rcases level as ⟨hb,hm,hn,lower⟩
  have e : [r.supplyGuard t] ⊢[PRAAx] d ≐ dimension (rank (nearRank x)) (sourceRank x) :=
    add_comm _ _
  dsimp only [N,u,ProjectionData.coefficientTests,ProjectionData.fromSeeds]
  ipra_rw [e] using [subst_total,subst_args,
    subst_central,subst_convolutionIdempotent,subst_ideal,subst_complement,subst_rationalLE,subst_multiply,
    subst_natCode,subst_inst2]
  exact coefficients_of_seed_orbit (s := fullCount (num 18480) x) D W j hp hb hm hn hq hℓ width lower places

/-- One family of retained columns for each of the two prime levels. -/
structure SeedPair where
  W : PTm 1
  j : PTm 1
  Y : PTm 1
  k : PTm 1

variable (w : RegularWitness) (v : SeedPair)

def withSeeds : RegularWitness :=
  let a := w.projection
  let e := querySpan r a.span
  { w with projection := { a with
      first := a.first.fromSeeds v.W v.j e.N e.args
      second := a.second.fromSeeds v.Y v.k e.N e.args } }

def seedRanks :=
  let e := querySpan r w.projection.span
  retainedRank r e.q e.q e.p v.W v.j ⋏ retainedRank r e.p e.q e.p v.Y v.k

theorem coefficients_of_ranks
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] seedRanks r w v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (onGroup r (withSeeds r w v)).projection.coefficients
      r.movingInputs (movingOrder r.tailOrder) := by
  let a := w.projection
  let e := querySpan r a.span
  let s := r.movingInputs
  let b := cofinalBase s cutoffCoordinate (movingOrder r.tailOrder)
  have link := link_with_fields r r.tailOrder (piStep s) (rootScale s) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have first : [r.supplyGuard r.tailOrder] ⊢[PRAAx] prime e.q := link.andE₁.andE₁
  have second : [r.supplyGuard r.tailOrder] ⊢[PRAAx] prime e.p := link.andE₁.andE₂
  have windows : [r.supplyGuard r.tailOrder] ⊢[PRAAx] interval b e.q ⋏ interval b e.p :=
    link.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI (coefficients_at_prime r r.tailOrder a.first v.W v.j first
    first.andE₁ second.andE₁ windows.andE₁ h.andE₁)
    (coefficients_at_prime r r.tailOrder a.second v.Y v.k second
      first.andE₁ second.andE₁ windows.andE₂ h.andE₂)

#print axioms coefficients_at_prime
#print axioms coefficients_of_ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
