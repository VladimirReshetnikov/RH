import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSampleError

/-! # The coordinate test for a framed sample

Read a segment of the actual table of differences. The two starting
digits select a class and a copy, while the observation selects the
column. This is a column program even after installing the class lists. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 88000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderCenterName renaming source → centerSource
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration renaming Inputs → SourceInputs
open SpreadColumnBasis (allColumns)
open SpreadRamifiedIndex (OrbitWitness interior)
open SpreadRamifiedIndex.OrbitWitness (reduced)
open TerminalCoefficientColumn (observations)
open TerminalLiftBranchCost (accurate branchCoordinates coordinatePrecision markedTrace
  readSource sampled_accurate_of_close)
open TerminalLiftCredit (Samples adjusted)
open TerminalLiftKernel (Program)
open TerminalLiftPayload.Family (columnReader info labelReader observationInput read responsePrecision)
open TerminalLiftResidual (close)
open TerminalRateBudget (scale)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (S : SourceInputs) (t B D K L v : PTm 1)
    (ε : PTm 2) (P : Program) (d : TraceData 1) (A T U V i j h τ a : PTm 1)

def sourceInput :=
  let p := adjusted S cutoffCoordinate t B D K L
  let J := scale p.H v
  let w := info d A T (var 0)
  observationInput τ a cutoffCoordinate J (p.E*p.F) p.y i j h U w

def sourceSum :=
  let p := adjusted S cutoffCoordinate t B D K L
  P.sum (sourceInput S t B D K L v d A T U i j h τ a) p.k

def sourceColumn :=
  readSource S cutoffCoordinate t (sourceSum S t B D K L v P d A T U i j h τ a) one

def signedColumn :=
  let w := info d A T (var 0)
  let C := sourceColumn S t B D K L v P d A T U i j h τ a
  branchCoordinates S cutoffCoordinate t D (read ε i j h U w) C d.coordinates one

def coordinateTest :=
  let p := adjusted S cutoffCoordinate t B D K L
  let q := responsePrecision d.rows (scale p.H v) (p.input v) (p.output v)
  close (observations V d.degree i d.coordinates d.support)
    (signedColumn S t B D K L v ε P d A T U i j h τ a)
    d.coordinates a zero one (coordinatePrecision d q)

theorem framed_accuracy (w : OrbitWitness) (sam : Samples) (g u : PTm 2) (f : Frame) (b : PTm 1)
    (gen : Generated M z) (hw : (w.sourceWidth ≐ one) ∈ theory M z)
    (srcF : centerSource S.leftModulus S.twist ∈ theory M z)
    (srcG : centerSource S.rightModulus S.twist ∈ theory M z)
    (six : dvd (num 6) S.leftModulus ∈ theory M z)
    (large : le (cutoffWithPlaces S t) cutoffCoordinate ∈ theory M z)
    (hB : le one B ∈ theory M z) (ha : lt a d.support ∈ theory M z) :
    let p := adjusted S cutoffCoordinate t B D K L
    let J := scale p.H v
    let out := markedTrace S cutoffCoordinate t d
    let s := TerminalLiftBranchCost.projected S cutoffCoordinate t B D K L v ε w.sourceWidth out.rows emptyProgram
    let G := framed (sampledFamily w S t D D sam s g u) f (var 0) b
    coordinateTest S t B D K L v ε G.program out A T U V i j h τ a ∈ theory M z →
    accurate G out A T U V i j h τ a p.k p.x J (p.E*p.F) p.y ∈ theory M z := by
  intro p J out s G near
  let src := w.src
  let Y := allColumns src.shape src.rows src.cell src.size (w.sourcePlaces S t D)
    (interior S cutoffCoordinate t D) src.classes w.maps.width
  let offset := G.program.blockOffset (labelReader (Syn.shift (w.repeats S t D)))
    (labelReader (reduced g src.classes)) (labelReader (reduced u (w.repeats S t D)))
  let c := columnReader (w.sourceSelector S t D)
  let F := sam.columnProgram S cutoffCoordinate t D w.sourceWidth G.program
    (labelReader (Syn.shift Y)) c offset
  have same : TerminalLiftBranchCost.projected S cutoffCoordinate t B D K L v ε w.sourceWidth out.rows F = G := rfl
  have step := sampled_accurate_of_close S cutoffCoordinate t B D K L v ε sam w.sourceWidth G.program
    (labelReader (Syn.shift Y)) c offset d A T U V i j h τ a
    gen hw srcF srcG six large hB ha
  dsimp only at step
  rw [same] at step
  exact step near

#print axioms framed_accuracy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
