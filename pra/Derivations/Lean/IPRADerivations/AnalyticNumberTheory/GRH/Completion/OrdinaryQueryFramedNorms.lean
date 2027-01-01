import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTranslatedSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMarkedAccuracy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftObservedNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramLiteral

/-! # Norms from two translated tables on the marked trace

Use the same root observations on both sides and evaluate their pure
traces at the group size times the required precision. The filling
height is computed from the marked matrix. Both scalar packets are units. -/

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 104000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame rankCount)
open PrincipalSlots (groupSize)
open TerminalGainArchCofinal (level)
open TerminalGeneratorGap (divisor)
open TerminalLatticeSource (integers observed radius gap traceCost)
open TerminalLiftBranchCost (markedTrace)
open TerminalLiftCredit (adjusted)
open TerminalLiftPayload (Family)
open TerminalLiftSamples (shortPair)
open TerminalLocalHeight (Budget)
open TerminalRateBudget (rates)
open TerminalRateObservations (Heights precision)
open TerminalRateSchedule (price)
open TerminalReferenceGram (budget filling_bound)
open TerminalTraceGenerator (regular)
open TerminalTraceGram renaming Data → TraceData
open TerminalTraceOne (allowances units selectedBudget observed_norms)

def sampleHeights (d : TraceData 1) (F H : PTm 1) : Heights :=
  ⟨radius F d.degree,divisor (gap F d.degree),H,budget d.filling d.rows d.coordinates,one,one⟩

theorem framed_norms {M : PRAModel} {z : M.V} (q : Request) (m n e L : PTm 1) (d : TraceData 1)
    (F μ H demand N b extra Q : PTm 1) (a a' : TranslatedTable)
    (s s' : Family) (f : Frame) (base : Budget)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) (var 0)) b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (int : integers F (succ e) ∈ theory M z) (rank : TerminalEulerRank.test F (succ e) ∈ theory M z)
    (hs : le one d.support ∈ theory M z)
    (cap : le (groupSize (var 0)) H ∈ theory M z) :
    let x : PTm 1 := var 0
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let out := markedTrace S cutoffCoordinate t
      {d with generator := observed F (succ e) μ, classes := rowCount b x}
    let w := framedOrbit q m n e L out
    let fee := price S cutoffCoordinate t (succ m) (level S cutoffCoordinate t D) D demand N
    let p := adjusted S cutoffCoordinate t (succ m) D fee.mesh fee.horizon
    let d := w.frame.trace
    let r := w.selectedRank S t D
    let h := sampleHeights d F H
    let U := pairData a a' x d r
    let W := selectedBudget p r base
    let T := precision U r h W p.H (succ extra)
    le (traceCost F d.degree (groupSize x*T)) μ ∈ theory M z →
    allowances h base ∈ theory M z →
    zle (ZT.ofNat (p.H*binaryLength Q)) W.short ∈ theory M z →
    shortPair M z U h r Q →
    (a.checks M z x d r T H p.Y ∧ a.responseTests M z x (framed s.single f x b) x p d r T) →
    (a'.checks M z x d r T H p.Y ∧ a'.responseTests M z x (framed s'.single f x b) x p d r T) →
    (regular d.generator d.degree ⋏ ((units U).field r).norms r
      (rates W p.H (monus d.columns r))) ∈ theory M z := by
  intro x S t D out w fee p d' r h U W T fine pos cost short left right
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  have bill := framed_charge q m demand N (monus d'.columns r) hN
  have hp := get bill.andE₁
  have paid := get bill.andE₂.andE₁
  have hr : le r d'.columns ∈ theory M z :=
    get (framed_lift_ranks q m n e L out hN).andE₁.andE₂.andE₂.andE₂.andE₁
  have hm : le one d'.degree ∈ theory M z := of_derivation .nil (Common.one_le_succ e)
  have ht : le one T ∈ theory M z := by
    ipra_derive []
    exact le_trans (Common.one_le_succ extra) (le_add_left _ _)
  have tr := ipra_fact [hm,int,rank,ht,fine,hg := hx.group_size_pos] =>
    TerminalLatticeSample.generator F d'.degree (groupSize x*T) μ hm int rank
      (Common.one_le_mul _ _ hg ht) fine
  have hf := of_derivation (M := M) (x := z) .nil (filling_bound d'.filling d'.rows d'.coordinates)
  have ready := sample a a' gen hx occupied s.single s'.single f p d' h W (succ extra) Q
    hm (get bill.andE₂.andE₂) hs hr hf cap tr
  have fixed : atCutoff p x = p := adjusted_at_query S t (succ m) D fee.mesh fee.horizon
  dsimp only at ready
  rw [fixed] at ready
  have obs := ready hp (of_derivation .nil (le_refl _)) cost short left.1 right.1 left.2 right.2
  ipra_derive [hp,paid,pos,obs]
  exact observed_norms (programs s.single s'.single f x b) p U r h base (succ extra) hp paid pos obs

#print axioms framed_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
