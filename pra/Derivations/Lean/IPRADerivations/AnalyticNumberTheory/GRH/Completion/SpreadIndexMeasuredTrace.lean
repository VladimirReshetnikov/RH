import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredFrame

/-! Assemble all trace tests for the measured packets. The number
of measured rows is positive because W has independent columns and
the selection is nonempty. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalFullRankSolver (fullColumns)
open RationalLocalLattice (width_le)
open TerminalLatticeSample (dimensions fieldInput liveEntries grid advanceGrid estimates independentAt
  comparisonAt)
open TerminalRateAccount (rates initial)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

private theorem trace_on_mesh (K : PTm 1)
    (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (field : Γ ⊢[PRAAx] fieldInput w.measuredProfile w.frame.cut (w.selectedRank S t D))
    (hb : Γ ⊢[PRAAx] le one w.frame.trace.rows)
    (hc : Γ ⊢[PRAAx] le one w.frame.trace.classes)
    (hx : Γ ⊢[PRAAx] le one w.maps.rows)
    (hr : Γ ⊢[PRAAx] le (w.selectedRank S t D) w.frame.trace.columns) :
    let e := (w.measuredAssembly S t D K).frame
    let r := w.selectedRank S t D
    let d := denominator S cutoffCoordinate t w.M
    let z := rates e.arch d e.trace.columns
    (Γ ⊢[PRAAx] estimates e.trace e.cut r z e.margin e.u) →
    (Γ ⊢[PRAAx] lt e.i e.trace.degree) →
    (Γ ⊢[PRAAx] independentAt e.trace e.cut r e.u e.i ⋏
      comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i) →
    (Γ ⊢[PRAAx] (w.measuredAssembly S t D K).traceData S t D) := by
  intro e r d z est hi frame
  have live := w.measured_live S t D K field
  have dim : Γ ⊢[PRAAx] dimensions e.trace r z :=
    .andI hb (.andI hc (.andI hx (.andI hr
      (TerminalRateBudget.positive (initial e.arch) d e.trace.columns hd))))
  have fine := w.measured_mesh (Γ := Γ) S t D K
  exact .andI live.andE₁ (.andI live.andE₂ (.andI dim (.andI fine.andE₁
    (.andI est (.andI hi (.andI fine.andE₂ frame))))))

theorem direct_trace (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.frame.trace.columns)
    (full : Γ ⊢[PRAAx] fullColumns (w.selectedW S t D) w.maps.rows (w.selectedRank S t D)) :
    Γ ⊢[PRAAx] (w.directFinal S t D).traceData S t D := by
  have hx := le_trans hr.andE₁ (width_le full)
  exact trace_on_mesh (w.directSeed S t D) S t D (w.directOrder S t D) hd
    (w.measured_units_input S t D) (le_refl one) (le_trans hx (le_add_right _ w.frame.trace.columns))
    hx hr.andE₂ (w.direct_estimates S t D hd hr.andE₂) (le_refl one) (w.direct_frame S t D hr full)

#print axioms direct_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
