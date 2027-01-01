import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSeed

/-! # The gain of the chain starting on the source column

The program accepts the actual source width term as an input.
Only the equality of this term to one is needed to apply the
initial column construction. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 57000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (initialDim initialStep initial_gain squaredGain)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGainCofinalSource (data)
open TerminalGramProducer (ratio)
open TerminalLiftKernel (Program)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftPayload (packed rates)
open TerminalLiftPayload.Family (observationInput extraData info)
open TerminalLiftTuple (edge)
open TerminalRateJetPrice (diagramClocks)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (b : Samples) (s : Inputs) (x t D : PTm 1)

def startJet (W : PTm 1) (F : Program) :=
  initialStep widthProgram (queryReader W) (b.program s x t D F).jet (queryReader (seedColumn s x t))

def startProgram (W : PTm 1) (F : Program) : Program :=
  {F with dim := initialDim widthProgram (queryReader W), jet := b.startJet s x t D W F}

theorem start_gain (F : Program) (W : PTm 1) (B M L j J path t₀ a₀ i l h V : PTm 1) (d : Data 1) (A T : PTm 1)
    (hw : Γ ⊢[PRAAx] W ≐ one)
    (hJ : Γ ⊢[PRAAx] le one J)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (later : Γ ⊢[PRAAx] le (harmonicHorizon (atNear s x t)) L)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t D M L)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    let P := b.startProgram s x t D W F
    let a := adjusted s x t B D M L
    let R := a.E*a.F
    let w := info d A T (var 0)
    let u := packed x J R a.y (extraData i l h V w)
    let o := observationInput t₀ a₀ x J R a.y i l h V w
    Γ ⊢[PRAAx] squaredGain (P.matrix P.jet o path j) (P.width o (succ j)) (P.width o j)
      (ratio (quoteNum rates j J u) (quoteDen rates j J u)) := by
  intro P a R w u o
  let e := edge F.radix o path j
  have iso := read_seed s x t B D M L W e j t₀ a₀ J R i l h V d A T hw srcF six large
  have full := b.gain s x t D F B M L j J path t₀ a₀ i l h V d A T
    hJ srcF srcG six large hB mesh later clocks hj
  exact initial_gain (step := (b.program s x t D F).jet) (fst_pair _ _) iso full

#print axioms start_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples
