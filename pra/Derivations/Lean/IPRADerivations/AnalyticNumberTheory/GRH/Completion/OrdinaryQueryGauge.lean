import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUpperClock
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeParameters
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairCofinal

/-! # The uniform gauge bounds at the ordinary query

The cofinal floor pays for the cubic exponent in the gauge comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelModulus (progressionModulus)
open SpreadLinkChosenPrime (rank near_rank)
open SpreadLinkPrincipal (first second)
open FinalLevelPlaceCount (fullCount)

theorem gauge_size {Γ : List (Fm PTm 1)} (s : PrimeRemainderPairedSourceConfiguration.Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (num 376) (succ (rank (nearRank x))) := by
  have square := SpreadPairCofinal.floor_square s x t large
  have hx : Γ ⊢[PRAAx] le two x := le_trans (by ipra_le!) square
  have h := Common.le_of_sq_le (le_trans square
    (admissible_rank_bounds x (le_trans Common.one_le_two hx)).andE₁)
  have bound := le_congr (.eqRefl _) (near_rank x hx) h
  unfold SpreadLinkRatio.lifts at bound
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le! with [bound]

theorem gauge_parameters_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let j := movingOrder t
    let b := cofinalBase s x j
    let m := progressionModulus s.leftModulus s.twist x
    let width := windowWidth s x j
    let M := first s.twist m b width * second s.twist m b width
    [r.supplyGuard t] ⊢[PRAAx] Gauges.parameters b M (fieldPrime s j)
      (succ (rank (nearRank x))) (fullCount s.leftModulus x) := by
  intro s x j b m width M
  exact Gauges.parameters_of_level (clocks_of_supply r t hN).andE₁
    (gauge_size s x j (r.supply_large t)) (upper_level_of_supply r t hN)

#print axioms gauge_size
#print axioms gauge_parameters_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
