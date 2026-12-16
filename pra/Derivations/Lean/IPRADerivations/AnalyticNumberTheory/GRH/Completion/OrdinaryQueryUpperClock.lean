import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkUpperClock
import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinatePrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrime

/-! # An upper level estimate at the ordinary query

Reuse the prime and the observation of π from the lower estimate.
The counter in the mass comparison pays the additional precision
needed for the root. The coordinate count itself remains an input. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (coordinate_price coordinate_size)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff windowWidth)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelModulus (progressionModulus)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open SpreadLinkFactors (numerator denominator)
open SpreadLinkRoot (weights)
open SpreadLinkRatio (combined places lifts scale)

theorem source_le_gap {n : ℕ} {Γ : List (Fm PTm n)} (x : PTm n) :
    Γ ⊢[PRAAx] le (sourceRank x) (SpreadBesselScale.halfGap x) := by
  have pos : Γ ⊢[PRAAx] le one (nearRank x) := pw_one_le Common.one_le_two _
  have small : Γ ⊢[PRAAx] le (sourceRank x) (auxiliaryRank x) :=
    Order.monus_le_of_le_add (by ipra_le! with [pos])
  exact le_trans small (le_base_pw (Common.one_le_succ (num 7)))

variable (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)

include hN

theorem upper_level_of_supply :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let j := movingOrder t
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x j
    let w := offWeight x (farCutoff s x j) b
    let u := length (fixedPlaces s x j)
    let m := progressionModulus s.leftModulus s.twist x
    let width := windowWidth s x j
    let M := first s.twist m b width * second s.twist m b width
    let ρ := rank (nearRank x)
    let P := combined (weights b w u f) (numerator (fieldDiscriminant s) f (rootScale s) (piStep s)) ρ f
    let Q := combined one (denominator (rootScale s) (piStep s)) ρ f
    [r.supplyGuard t] ⊢[PRAAx] le (pw (fieldPrime s j) (two*f)*pw b (num 14*f)*pw Q two)
      (pw (pw M (places ρ f)*P) two) := by
  intro s x j f b w u m width M ρ P Q
  have src := r.supply_sources t
  have clock := clocks_of_supply r t hN
  have hf := clock.andE₁.andE₁.andE₂.andE₂.andE₂.andE₁
  have cost : [r.supplyGuard t] ⊢[PRAAx] le (two*lifts ρ) (rootScale s) := by
    unfold rootScale massPower
    exact le_trans (mul_le_mul_left two (le_trans (le_add_left _ _)
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hf)))) (le_succ_self _)
  exact SpreadLinkUpperClock.chosen s x j (fieldDiscriminant s) (piStep s) (rootScale s)
    src.andE₁ src.andE₂ (r.supply_large t) hf clock.andE₂.andE₁ cost
    (bracket_of_supply r t _ hN (le_add_right _ _))

omit hN in
theorem coordinate_price_of_supply (C a : PTm 1) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x (movingOrder t)
    let k := sourceRank x
    [r.supplyGuard t] ⊢[PRAAx] le C (pw (k+x*b) (k*f)) ⟶ le (num 4*a) (num 3*(k*f)) ⟶
      le (scale k f C * pw b a) (pw b (two*(k*f))) := by
  intro s x f b k
  have src := r.supply_sources t
  have base := SpreadBesselCofinal.base s x (movingOrder t) src.andE₁ src.andE₂ (r.supply_large t)
  have hx := base.andE₂.andE₂.andE₁
  have large : [r.supplyGuard t] ⊢[PRAAx] le two x := le_trans (by ipra_le!) hx
  have ranks := admissible_rank_bounds x (le_trans Common.one_le_two large)
  have upper : [r.supplyGuard t] ⊢[PRAAx] le k (pw x (num 6)) := by
    have e := ranks.andE₂.andE₂.andE₂.andE₁
    have extra : [r.supplyGuard t] ⊢[PRAAx] le (succ (auxiliaryRank x)) (num 4 * pw x (num 5)) := by
      ipra_le! with [e,pw_one_le (le_trans Common.one_le_two large) (num 5)]
    exact le_trans (Common.monus_le_self _ _) (le_trans extra (by ipra_pow_le with [hx]))
  have size := coordinate_size large upper (le_trans base.andE₂.andE₂.andE₂.andE₁
    base.andE₂.andE₂.andE₂.andE₂)
  have hk := (SpreadBesselScale.ranks x hx).andE₂.andE₁
  have hb : [r.supplyGuard t] ⊢[PRAAx] le one b := le_trans (by ipra_le!) base.andE₁
  ipra_enter [coord,room] with [hk,hb,size]
  exact coordinate_price hk hb coord size room

#print axioms upper_level_of_supply
#print axioms coordinate_price_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
