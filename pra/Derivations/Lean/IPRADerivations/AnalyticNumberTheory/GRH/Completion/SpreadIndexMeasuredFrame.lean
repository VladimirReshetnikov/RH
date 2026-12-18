import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredControl
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredMesh

/-! The computed Gram height and discrepancy prove both analytic
frame tests on the measured table. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalFullRankSolver (fullColumns)
open RationalLocalLattice (width_le)
open TerminalLatticeSample (admissible advanceGrid source_of_field frame_of_gram independentAt comparisonAt)
open TerminalGeneratorFilling (filling)
open TerminalReferenceGram (filling_bound)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

private theorem from_control (e : OrbitFrame) (r U : PTm 1)
    (ready : Γ ⊢[PRAAx] admissible e.trace)
    (cols : Γ ⊢[PRAAx] le one e.trace.columns)
    (rows : Γ ⊢[PRAAx] le one e.trace.support)
    (hr : Γ ⊢[PRAAx] le r e.trace.columns)
    (fill : Γ ⊢[PRAAx] filling e.trace.filling e.trace.rows e.trace.coordinates e.margin.filling)
    (hi : Γ ⊢[PRAAx] lt e.i e.trace.degree)
    (fine : Γ ⊢[PRAAx] le (advanceGrid e.trace e.cut e.margin.filling e.J e.V) e.u)
    (test : Γ ⊢[PRAAx] e.gramControl r U) :
    Γ ⊢[PRAAx] independentAt e.trace e.cut r e.u e.i ⋏
      comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i := by
  have f := frame_of_gram e.trace e.cut r e.margin.filling e.J e.V e.u e.i U ready cols rows hr
    fill hi fine test.andE₁ test.andE₂.andE₁
  exact .andI f.andE₁ (.andI f.andE₂ test.andE₂.andE₂)

theorem direct_frame
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.frame.trace.columns)
    (full : Γ ⊢[PRAAx] fullColumns (w.selectedW S t D) w.maps.rows (w.selectedRank S t D)) :
    let e := (w.directFinal S t D).frame
    let r := w.selectedRank S t D
    Γ ⊢[PRAAx] independentAt e.trace e.cut r e.u e.i ⋏
      comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i := by
  intro e r
  let a := w.directSeed S t D
  let k := w.directOrder S t D
  have live := a.measured_live S t D k (w.measured_units_input (Γ := Γ) S t D)
  have ready := source_of_field e.trace e.cut r live.andE₁
  exact from_control e r (w.directLower S t D) ready (le_trans hr.andE₁ hr.andE₂)
    (le_trans hr.andE₁ (width_le full)) hr.andE₂
    (filling_bound e.trace.filling e.trace.rows e.trace.coordinates) (le_refl one)
    (a.measured_mesh S t D k).andE₂ (w.direct_control S t D hr full)

#print axioms direct_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
