import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSeedGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftOperator

/-! # The edge tests in a generated model

Install the sampled program with the specified initial width in a
response family. The operator tail then reduces to the projection
and approximation tests on the resulting response. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 68000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open TerminalGainArchActualPrice (meshFloor)
open TerminalLiftPayload (Family)
open TerminalRateBudget (scale scale_positive)
open TerminalRateJetPrice (diagramClocks)
open TerminalTraceGram (Data)

variable {M : PRAModel} {z : M.V} (b : Samples) (s : Inputs) (x t D : PTm 1)

def startFamily (W : PTm 1) (F : Family) : Family :=
  {F with program := b.startProgram s x t D W F.program}

theorem start_tail (W : PTm 1) (F : Family) (B K L v : PTm 1) (d : Data 1)
    (A T U V i j h τ l : PTm 1)
    (hw : (W ≐ one) ∈ theory M z)
    (srcF : source s.leftModulus s.twist ∈ theory M z)
    (srcG : source s.rightModulus s.twist ∈ theory M z)
    (six : dvd (num 6) s.leftModulus ∈ theory M z)
    (large : le (cutoffWithPlaces s t) x ∈ theory M z)
    (hB : le one B ∈ theory M z)
    (mesh : le (meshFloor s x t) K ∈ theory M z)
    (later : le (harmonicHorizon (atNear s x t)) L ∈ theory M z)
    (clocks : diagramClocks s x t D K L ∈ theory M z) :
    let p := adjusted s x t B D K L
    let J := scale p.H v
    let Q := b.startFamily s x t D W F
    le one p.H ∈ theory M z →
    Q.operatorEnd M z d A T U V i j h (var 0) τ l p.k x J (p.E*p.F) p.y (p.input v) (p.output v) →
    Q.operatorTail M z d A T U V i j h (var 0) τ l p.k x J (p.E*p.F) p.y (p.input v) (p.output v) := by
  intro p J Q hp finish
  refine ⟨?_,finish⟩
  intro path _ a ha
  ipra_derive [hw,srcF,srcG,six,large,hB,mesh,later,clocks,hp,ha]
  exact b.start_gain s x t D F.program W B K L a J path τ l i j h U d A T hw
    (scale_positive p.H v hp) srcF srcG six large hB mesh later clocks ha

#print axioms start_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples
