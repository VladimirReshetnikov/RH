import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredAssembly

/-! Both observation grids are included in the assembled mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (grid advanceGrid)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)

theorem measured_mesh {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D K : PTm 1) :
    let e := (w.measuredAssembly S t D K).frame
    let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
    Γ ⊢[PRAAx] le (grid e.trace e.cut (w.selectedRank S t D) rate e.margin) e.u ⋏
      le (advanceGrid e.trace e.cut e.margin.filling e.J e.V) e.u := by
  intro e rate
  let b := grid e.trace e.cut (w.selectedRank S t D) rate e.margin
  let c := advanceGrid e.trace e.cut e.margin.filling e.J e.V
  have mesh : e.u = w.frame.u + b + c := rfl
  rw [mesh]
  exact .andI (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_left _ _)

#print axioms measured_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
