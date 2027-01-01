import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedCoordinates

/-! # Translated response tests from signed coordinates

For each occupied column, compare the translated observation with the
computed signed column at the precision charged to the filling matrix.
The query supplies the source, size, seed and path conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 92000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame rankCount)
open TerminalLiftBranchCost (markedTrace)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrincipalSlots (groupSize)
open TerminalGainArchCofinal (level)
open TerminalLiftCredit (Samples adjusted)
open TerminalRateSchedule (price)
open TerminalTraceGram renaming Data → TraceData

variable (q : Request) (m n e L : PTm 1) (d : TraceData 1)

namespace TranslatedTable

theorem framed_responses_of_close {M : PRAModel} {z : M.V} (a : TranslatedTable)
    (demand N b T : PTm 1) (sam : Samples) (g u ε : PTm 2) (f : Frame)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) (var 0)) b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let out := markedTrace S cutoffCoordinate t d
    let w := framedOrbit q m n e L out
    let fee := price S cutoffCoordinate t (succ m) (level S cutoffCoordinate t D) D demand N
    let d := w.frame.trace
    let x : PTm 1 := var 0
    let p := adjusted S cutoffCoordinate t (succ m) D fee.mesh fee.horizon
    let r := w.selectedRank S t D
    let v := monus d.columns r
    let A := a.packets x d r
    let s := TerminalLiftBranchCost.projected S cutoffCoordinate t (succ m) D fee.mesh fee.horizon v ε w.sourceWidth
      d.rows emptyProgram
    let P := sampledFamily w S t D D sam s g u
    (∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h d.classes ∈ theory M z →
      ∀ τ, lt τ (groupSize x) ∈ theory M z → ∀ l, lt l d.support ∈ theory M z →
        let U := cell A h j
        coordinateTest S t (succ m) D fee.mesh fee.horizon v ε (framed P f x b).program d A T U
          (entry (cell a.responses h j) τ) i j h τ l ∈ theory M z) →
    a.responseTests M z x (framed P.single f x b) x p d r T := by
  intro S t D out w fee d' x p r v A s P near
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  have src := q.supply_sources q.tailOrder
  have large : le (cutoffWithPlaces S t) cutoffCoordinate ∈ theory M z := by
    apply get
    exact le_trans (le_add_right _ _) (le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂)
  have hw := get (framed_source q m n e L out hN).andE₁
  refine framed_responses q m n e L out a demand N b T sam g u ε f gen hx complete hN guard ?_
  intro i hi j hj h hh τ hτ l hl
  exact framed_accuracy S t (succ m) D fee.mesh fee.horizon v ε d' A T (cell A h j)
    (entry (cell a.responses h j) τ) i j h τ l w sam g u f b gen hw
    (get src.andE₁) (get src.andE₂) (get (modulus_six q)) large (get (Common.one_le_succ m)) hl
    (near i hi j hj h hh τ hτ l hl)

#print axioms framed_responses_of_close

end TranslatedTable
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
