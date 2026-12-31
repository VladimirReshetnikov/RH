import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankTuples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabelTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSamples

/-! # Reading the actual class counts in a lift sample

The settled price uses exactly the near rank as its number of lifts.
At that length the common list bound applies inside every packet, on
either side of the sample, even for ranks depending on the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSamples

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (TransportLevel codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryMovingTrace (Frame FamilyBounds movingRelation rankInput rankValue rankCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLiftPayload (Family)
open TerminalLiftPayload.Family (labelReader)
open TerminalLiftSettled (actual)
open TerminalRateBudget (scale)
open TerminalRateCeiling (top bottom)
open TerminalRestrictedMassPrice (mass)
open TerminalTraceGram (Data)

def withLists (s : Family) (R : PTm 3) (f : Frame) (X y b : PTm 1) : Family :=
  let rows := FirstCover.radix R (f.tag (inst1 X y)) b y
  {s with program := {s.program with radix := labelReader rows}}

def sideTests (M : PRAModel) (x : M.V) (s : Family) (v : PTm 1) (p : TerminalLiftSettled.Price)
    (a : Data 1) (A r T E L : PTm 1) :=
  let u := monus a.columns r
  let J := scale p.H u
  s.labelTests M x a A r T E (mass p.H u p.Y) L p.y v p.k p.x J (p.E*p.F)
    (top J (p.input u)) (bottom J (p.input u)) (top J (p.output u)) (bottom J (p.output u))

theorem side_iff_frame_tests {M : PRAModel} {x : M.V} {F : TransportLevel}
    {d X c y b : PTm 1}
    (gen : Generated M x)
    (bounds : FamilyBounds M x F d (rankInput X) rankValue c (inst1 (rankCount X) y) y)
    (complete : FirstCover.Simultaneous M x
      (movingRelation F codeRows codeIndex d (rankInput X) rankValue c) (inst1 (rankCount X) y) b y)
    (hw : le (num 40) (inst1 X y) ∈ theory M x)
    (s : Family) (f : Frame) (S : Inputs) (t B D z l : PTm 1)
    (a : Data 1) (A r T E L : PTm 1) :
    let R := movingRelation F codeRows codeIndex d (rankInput X) rankValue c
    let g := withLists s R f X y b
    let p := actual S (inst1 X y) t B D z l
    side g (var 0) p a A r T E L ∈ theory M x ↔ sideTests M x g (var 0) p a A r T E L := by
  intro R g p
  let u := monus a.columns r
  let J := scale p.H u
  have cap := (bounds.frame_tuples complete hw f).1
  exact g.reads_iff_tests a A r T E (mass p.H u p.Y) L p.y (var 0) p.k p.x J (p.E*p.F)
    (top J (p.input u)) (bottom J (p.input u)) (top J (p.output u)) (bottom J (p.output u))
    gen rfl cap

#print axioms side_iff_frame_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSamples
