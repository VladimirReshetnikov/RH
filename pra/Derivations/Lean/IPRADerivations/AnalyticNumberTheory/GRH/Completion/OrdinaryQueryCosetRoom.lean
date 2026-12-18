import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCutKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCosetCount

/-! # The ordinary query has room for whole source periods

The interior alphabet at the exceptional level is at most b^(25 m).
The free middle rank exceeds 25 m by at least seven, which pays for
the fourth moment threshold and the four-copy construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1980000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open FinalLevelPlaceCount (fullCount full_count_eq)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank near_rank)
open SpreadLinkFilling (interval)
open SpreadRamifiedIndex (RegularWitness interior selected_parameters)
open SpreadSplit.Bessel (cosetCount coset_room)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (base)

variable (r : Request) (t : PTm 1)

def sourcePeriod :=
  let z := interior r.movingInputs cutoffCoordinate (movingOrder t) (fieldDiscriminant r.movingInputs)
  pw (succ z) (fullCount (num 18480) cutoffCoordinate)

theorem period_places (M p : PTm 1) :
    let w := data r.movingInputs cutoffCoordinate (movingOrder t) M p
    [r.supplyGuard t] ⊢[PRAAx] fullCount (num 18480) cutoffCoordinate ≐ w.placeCount := by
  intro w
  have six : [r.supplyGuard t] ⊢[PRAAx] dvd (num 6) r.movingInputs.leftModulus := by
    rw [query_modulus]
    exact dvd_of_eq' (Common.succ_pos (num 5)) (show _ ⊢[PRAAx] num 18480 ≐ num 6*num 3080 by ipra_ring)
  rw [← query_modulus r]
  exact full_count_eq _ _ (r.supply_sources t).andE₁.andE₁ six

theorem period_alphabet (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let j := movingOrder t
    let z := interior s x j (fieldDiscriminant s)
    [r.supplyGuard t] ⊢[PRAAx] le (succ z) (pw (base s x j) (num 25*nearRank x)) := by
  intro s x j z
  have src := r.supply_sources t
  have d := field_of_supply r t hN
  have sel := selected_parameters s x j one (fieldDiscriminant s) one src.andE₁ src.andE₂
    Prf.hyp0.andE₂.andE₂ (selected_query r hN).andE₂.andE₁.wk Prf.hyp0.andE₂.andE₁
    (le_refl one) (.andI d.andE₁ d.andE₂.andE₁)
  have win := (prime_of_supply r t one hN).andE₂.andE₂.andE₂
  exact le_trans (le_congr (.eqRefl _) sel.andE₁.eqSymm (le_succ_self _)) win.andE₂

theorem period_exponents (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let x := cutoffCoordinate
    [r.supplyGuard t] ⊢[PRAAx] le two (base r.movingInputs x (movingOrder t)) ⋏
      le (num 25*nearRank x+num 7) (sourceRank x) := by
  intro x
  let a := rank (nearRank x)
  have src := r.supply_sources t
  have sz := SpreadBesselCofinal.base _ _ _ src.andE₁ src.andE₂ (r.supply_large t)
  have scale := near_rank x (le_trans (by ipra_le!) sz.andE₂.andE₂.andE₁)
  have cap : [r.supplyGuard t] ⊢[PRAAx] le (num 32000*pw (succ a) (num 9)) (sourceRank x) :=
    (moment_clocks_of_supply r t hN one one one one one one).andE₂.andE₂.andE₁
  have low : [r.supplyGuard t] ⊢[PRAAx] le (num 32000*succ a) (sourceRank x) :=
    le_trans (mul_le_mul_left _ (le_base_pw (Common.one_le_succ (num 8)))) cap
  refine .andI (le_trans (by ipra_le!) sz.andE₁) ?_
  change _ ⊢[PRAAx] nearRank x ≐ two*a+two at scale
  ipra_le! with [low,scale]

theorem query_coset_room (v : RegularWitness)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let e := querySpan r v.projection.span
    let x := cutoffCoordinate
    let b := base r.movingInputs x (movingOrder r.tailOrder)
    let P := sourcePeriod r r.tailOrder
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le (((pw b (num 4)+num 3)+one)*(P*num 4))
      (cosetCount e.q e.p (rank (nearRank x)) (sourceRank x) e.f) := by
  intro e x b P
  let s := r.movingInputs
  have link := link_with_fields r r.tailOrder (piStep s) (rootScale s) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have win : [r.supplyGuard r.tailOrder] ⊢[PRAAx] interval b e.q ⋏ interval b e.p :=
    link.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  have fields := bessel_fields r v false hN
  have room := period_exponents r r.tailOrder hN
  have low : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le b e.q :=
    le_trans (le_base_pw (Common.one_le_succ (num 9))) win.andE₁.andE₁
  exact coset_room fields.andE₁ fields.andE₂.andE₁ room.andE₁ low
    (query_place_positive r hN) room.andE₂ (period_alphabet r r.tailOrder hN)

#print axioms period_places
#print axioms period_alphabet
#print axioms period_exponents
#print axioms query_coset_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
