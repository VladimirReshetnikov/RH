import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftDiagramProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEdgeCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTupleInput

/-! # Reading the level widths from the paid observation

The payload used to pay the row costs contains all the data for the
dimension program. Its other arguments, including the observation
precision and class labels, can be arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 41000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainCofinalSource (data)
open TerminalLiftDiagramReader (dimension dimension_at)
open TerminalLiftPayload.Family (observationInput)
open TerminalRateDiagramRows (rowProgram)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)}

def widthProgram := dimension rowProgram

theorem width_read (s : Inputs) (x t B I M L j T a J D l q h U v : PTm 1)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let y := (adjusted s x t B I M L).y
    Γ ⊢[PRAAx] inst2 widthProgram j (observationInput T a x J D y l q h U v) ≐ levelWidth s x t j := by
  let z := data s x t B zero
  let P := adjusted s x t B I M L
  have split := (TerminalGainArchPlacePartition.cofinal s x t large src.andE₁ six).andE₂
  exact dimension_at rowProgram j T a x J D z.rank (auxiliaryRank x) (x*z.base) z.base
    (offWeight x z.far z.base) M L P.E (periodAt s x t I M L + extraPeriod s x L) l q h U v split

#print axioms width_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
