import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchTop
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchFlag
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchRoom

/-! # Cost and positive target width at the ordinary query

The same jet clocks used to bound the edges pay for the adjusted
period. A retained seed in the terminal diagram gives a target row. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 74000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (seedIndex_spec)
open GaussianFillingBranch (room_fits)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalGainArchCofinal (level)
open TerminalLiftBranchCost (target_branches target_room target_valid targetWidth)
open TerminalLiftCredit (adjusted adjusted_paid)
open TerminalRateClearing (exact_scale)
open TerminalRateHeckeBudget (jet_mesh_room)
open TerminalRateSchedule (price)

theorem framed_charge (q : Request) (m demand N v : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let fee := price S cutoffCoordinate t (succ m) (level S cutoffCoordinate t D) D demand N
    let p := adjusted S cutoffCoordinate t (succ m) D fee.mesh fee.horizon
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] le one p.H ⋏ p.paid v ⋏ le one (targetWidth S cutoffCoordinate t) := by
  intro S t D fee p
  have supply : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have src := q.supply_sources q.tailOrder
  have disc := field_of_supply q q.tailOrder hN
  have large : [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) supply.andE₂.andE₂)
  have clocks := TerminalRateJetPrice.at_price S cutoffCoordinate t (succ m) D demand N
    (query_modulus q) src supply.andE₂.andE₂ supply.andE₂.andE₁ (Common.one_le_succ m)
    (.andI disc.andE₁ disc.andE₂.andE₁)
  have mesh := jet_mesh_room S cutoffCoordinate t (succ m) zero one fee.mesh
    src.andE₁ src.andE₂ (modulus_six q) large (Common.one_le_succ m) clocks.andE₁
  have fit := room_fits (target_branches S cutoffCoordinate t src.andE₁ src.andE₂ large)
    (target_room S cutoffCoordinate t src.andE₁ src.andE₂ large)
  have row := (seedIndex_spec (target_valid S cutoffCoordinate t) fit).andE₁
  refine .andI (exact_scale S cutoffCoordinate t (succ m) src.andE₁ src.andE₂ large
    (Common.one_le_succ m)).andE₁ (.andI ?_ (le_trans (Common.one_le_succ _) row))
  have jet := clocks.andE₂.andE₂.andE₂.andE₂
  exact adjusted_paid S cutoffCoordinate t (succ m) D fee.mesh fee.horizon v src (modulus_six q)
    large (Common.one_le_succ m) (le_trans mesh.andE₁ mesh.andE₂.andE₁)
    jet.andE₂.andE₂.andE₂.andE₁

#print axioms framed_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
