import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTargetCount

/-! # Two height checks for polynomial plans

The computed row selection has at most as many columns as rows.
The class count fits the weight base, and the entry budget already
includes the group order. The diagram bounds the row count, leaving
the entry budget and the height of the selected filling. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 80000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrincipalSlots (groupSize)
open TerminalDeterminantProduct (two_le_factor directRoom)
open TerminalGainCofinalSource (data geometry placeCount_positive)
open TerminalLiftBranchCost (paired_target_count target_full target_width_room)
open TerminalLiftKernel.Program (classes)
open TerminalLongFormBudget (rankFactor)
open TerminalRateAccount (units)

variable {M : PRAModel} {z : M.V}

theorem class_room (q : Request) (m : PTm 1) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    [q.supplyGuard q.tailOrder] ⊢[PRAAx]
      le (classes cutoffCoordinate) (pw two (directRoom S t (succ m))) := by
  intro S t
  let Δ := [q.supplyGuard q.tailOrder]
  let X := cutoffCoordinate
  let B := succ m
  let o := data S X t B zero
  have src := q.supply_sources q.tailOrder
  have large := q.supply_large q.tailOrder
  have hs := geometry S X t B zero src.andE₁ src.andE₂ large (Common.one_le_succ m)
  have hx : Δ ⊢[PRAAx] le one X := le_trans (by ipra_le!) hs.andE₁
  have hb : Δ ⊢[PRAAx] le (pw X (num 30)) o.base :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) hs.andE₂.andE₂.andE₂.andE₂.andE₁
  have hf := le_trans Common.one_le_two
    (two_le_factor S X t B zero src.andE₁ src.andE₂ large (Common.one_le_succ m))
  have hc := placeCount_positive S X t B zero src.andE₁.andE₁
  have hu : Δ ⊢[PRAAx] le o.base (units o) :=
    le_congr ((one_mul (one*o.base)).eqTrans (one_mul _)) (.eqRefl _)
      (Common.mul_le_mul hc (mul_le_mul_right o.base hx))
  exact pw_le_pw_exp Common.one_le_two (le_trans hb
    (le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul hf hu)))

variable (a : PoolPlan) (q : Request) (b : PTm 1)

theorem row_room :
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (a.rows q b).rows
      (pw two (directRoom q.movingInputs (movingOrder q.tailOrder) (succ a.grid))) := by
  have supply : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have src := q.supply_sources q.tailOrder
  exact target_width_room q.movingInputs (movingOrder q.tailOrder) _ src.andE₁ src.andE₂ (modulus_six q)
    (le_trans (le_add_right _ _) supply.andE₂.andE₂) (Common.one_le_succ a.grid)

def heightTests :=
  let h := a.heights q b
  let cap := pw two (directRoom q.movingInputs (movingOrder q.tailOrder) (succ a.grid))
  le h.entries cap ⋏ le h.filling cap

theorem sizes_of_heights (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hb : le one b ∈ theory M z) (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.heightTests q b ∈ theory M z) : a.sizes q b ∈ theory M z := by
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  have h := (hx.row_count_of_occupied gen (hx.rank_family.occupied_of_positive hb)).2
  rw [inst1_var] at h
  have budget := of_derivation (ipra_uses [guard]) (class_room q a.grid)
  have rows := of_derivation (ipra_uses [guard]) (a.row_room q b)
  ipra_derive [checks,h,budget,rows]
  have dim := le_congr (.eqRefl _) (paired_target_count S cutoffCoordinate t)
    (target_full (Γ := []) S cutoffCoordinate t).andE₁
  refine .andI rows (.andI (le_trans h budget) (.andI (le_trans dim.ofNil rows) (.andI ?_ checks)))
  exact le_trans (le_add_right (groupSize (var 0)) _) checks.andE₁

#print axioms class_room
#print axioms row_room
#print axioms sizes_of_heights

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
