import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalSeeds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelLevel

/-! # The ordinary window gives room for both Bessel character tests

Read both primes at the dimension used by the Bessel coordinates.
The place count and the lower endpoint of each window give the
strict size bound required in the energy estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (factorModulus)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open Primes (prime)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLevelScale (coefficient)
open SpreadLinkChosenPrime (rank)
open SpreadLinkFilling (interval)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSingular (field)
open SpreadSplit (room_of_level_places)

variable (r : Request)

theorem bessel_at_window (t : PTm 1) {p : PTm 1}
    (hp : [r.supplyGuard t] ⊢[PRAAx] prime p)
    (window : [r.supplyGuard t] ⊢[PRAAx] interval (cofinalBase r.movingInputs cutoffCoordinate
      (movingOrder t)) p) :
    let x := cutoffCoordinate
    let d := dimension (rank (nearRank x)) (sourceRank x)
    let f := fullCount (num 18480) x
    [r.supplyGuard t] ⊢[PRAAx] field p d ⋏ le (two*f) (pred p) := by
  intro x d f
  let b := cofinalBase r.movingInputs x (movingOrder t)
  ipra_rcases bessel_level_of_supply r t window.andE₁ as ⟨hb,_,hd,level⟩
  have hk : [r.supplyGuard t] ⊢[PRAAx] le one (coefficient b) :=
    by ipra_pos with [hb] using [b,coefficient]
  have pos := le_trans Common.one_le_two hd
  have fit := room_of_level_places p (coefficient b) d _ f hk pos level
    (places_of_supply r t window.andE₂)
  exact .andI (.andI hp.andE₁ (.andI pos hp)) fit.andE₂

theorem bessel_fields (w : RegularWitness) (side : Bool)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let e := querySpan r w.projection.span
    let d := dimension (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] field e.q d ⋏ field e.p d ⋏
      le (two*e.f) (pred (factorModulus side e.q e.p)) := by
  intro e d
  let s := r.movingInputs
  let b := cofinalBase s cutoffCoordinate (movingOrder r.tailOrder)
  have h := link_with_fields r r.tailOrder (piStep s) (rootScale s) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have win : [r.supplyGuard r.tailOrder] ⊢[PRAAx] interval b e.q ⋏ interval b e.p :=
    h.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  have q := bessel_at_window r _ h.andE₁.andE₁ win.andE₁
  have p := bessel_at_window r _ h.andE₁.andE₂ win.andE₂
  refine .andI q.andE₁ (.andI p.andE₁ ?_)
  cases side
  · exact q.andE₂
  · exact p.andE₂

#print axioms bessel_at_window
#print axioms bessel_fields

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
