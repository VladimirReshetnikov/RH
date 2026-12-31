import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAdjacentEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftFrameObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabelIndices

/-! # The class comparison at the matrix input of a lift observation

Use the actual program after installing the ordinary class lists.
The edge below is the argument of both matrix programs. Its decoding
uses the generator of the ambient model, independently of the packet. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 74000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderAdmissibleRanks (nearRank)
open TerminalLiftPayload (Family)
open TerminalLiftPayload.Family (info observationInput label_indices)
open TerminalLiftSamples (withLists)
open TerminalLiftTuple (count edge)

variable {M : PRAModel} {z : M.V} {x e : PTm 1}

def observationEntries (M : PRAModel) (z : M.V) (f : Frame) (b x e : PTm 1) : Prop :=
  ∀ (s : Family) (d : TerminalTraceGram.Data 1) (A T t a J D y l j h U : PTm 1)
    (F G : PTm 2) (Y r u w v q p : PTm 1),
    let W := inst1 cutoffCoordinate x
    let g := withLists s (rankComparison codeRows codeIndex) f cutoffCoordinate x b
    let o := observationInput t a W J D y l j h U (info d A T (var 0))
    ∀ k i, lt k (count g.program.radix o (nearRank W)) ∈ theory M z →
      lt i (nearRank W) ∈ theory M z →
      edgeComparison f b x e i (edge g.program.radix o k i) F G Y r u w v q p ∈ theory M z

theorem dominatesAt.observation_entries (hi : dominatesAt M z x)
    (f : Frame) (b : PTm 1) (last : finalPoint f x e ∈ theory M z) :
    observationEntries M z f b x e := by
  intro s d A T t a J D y l j h U F G Y r u w v q p W g o k i hk hi'
  have indices := of_derivation (M := M) (x := z) .nil
    (label_indices (classRadix f b x) d A T t a W J D y l j h U (var 0) (nearRank W) k i)
  obtain ⟨size,rest⟩ := mem_and_iff.mp indices
  have packed := (mem_and_iff.mp rest).2
  have bound : lt k (count (classRadix f b x) (var 0) (nearRank W)) ∈ theory M z := by
    ipra_derive [hk,size]
    exact lt_congr (.eqRefl _) size hk
  exact hi.adjacent_entries f F G Y r u w v q p bound hi' packed last

#print axioms dominatesAt.observation_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
