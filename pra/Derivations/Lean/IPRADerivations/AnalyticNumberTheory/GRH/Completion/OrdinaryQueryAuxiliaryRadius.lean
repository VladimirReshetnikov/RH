import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTargetRadius

/-! # Short-column tests from the coordinates before filling

It suffices to identify each auxiliary column in each class as a
multiple of one marked coefficient column. A multiple may vanish.
The ordinary group size fits the same budget as the class count. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 95000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrincipalSlots (groupSize)
open TerminalDeterminantProduct (directRoom)
open TerminalGeneratorReference (referenceClasses)
open TerminalLiftBranchCost (generatorBlocks target_radius target_exponent_room)

variable {M : PRAModel} {z : M.V} (q : Request)

theorem group_room (m : PTm 1) (hx : dominatesAt M z (var 0))
    (guard : q.supplyGuard q.tailOrder ∈ theory M z) :
    le (groupSize (var 0))
      (pw two (directRoom q.movingInputs (movingOrder q.tailOrder) (succ m))) ∈ theory M z := by
  have hg := hx.group_size_bound
  have large := hx.cutoff_40
  rw [inst1_var] at hg large
  have cap := of_derivation (ipra_uses [guard]) (class_room q m)
  ipra_derive [hg,large,cap]
  have pos := le_trans (Common.one_le_succ _) large
  exact le_trans hg (le_trans (pw_le_pw_exp Common.one_le_two
    (pw_le_pw_exp pos (show _ ⊢[PRAAx] le (num 25) (num 30) by ipra_le!))) cap)

variable (a : PoolPlan) (b : PTm 1)

def generatorTests (extra refinement : PTm 1) (M : PRAModel) (z : M.V) :=
  let μ := a.mesh q b extra refinement
  let r := a.rank q b
  let d := sampleTrace a.left a.right (a.rows q b) a.polynomial r μ
  let test := fun A => ∀ i, lt i d.degree ∈ theory M z →
    let X := referenceClasses A d.degree i d.classes d.coordinates d.columns d.group d.support r
    generatorBlocks q.movingInputs (movingOrder q.tailOrder) M z X d.classes d.columns r d.group
  test d.conjugate ∧ test d.original

theorem short_of_generators (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (tests : ∀ extra refinement, a.generatorTests q b extra refinement M z) :
    a.shortTests q b M z := by
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := succ a.grid
  have supply : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have src := q.supply_sources q.tailOrder
  have room := of_derivation (ipra_uses [guard]) (target_exponent_room S t B src.andE₁ src.andE₂
    (modulus_six q) (le_trans (le_add_right _ _) supply.andE₂.andE₂) (Common.one_le_succ a.grid))
  have hb := of_derivation (ipra_uses [guard]) (framed_charge q a.grid zero zero zero hN).andE₂.andE₂
  have hg := group_room q a.grid hx guard
  right
  intro extra refinement
  obtain ⟨left,right⟩ := tests extra refinement
  exact ⟨fun i hi => target_radius S t B gen hb hg room (left i hi),
    fun i hi => target_radius S t B gen hb hg room (right i hi)⟩

#print axioms group_room
#print axioms short_of_generators

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
