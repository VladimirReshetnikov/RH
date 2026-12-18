import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredBounds

/-! # Frame comparison on the measured coordinates

Use the sole rational label at the true sampling mesh. The identity
dictionary covers the stored columns and the scalar ratios, so the
mirror comparison needs no bound on a change of coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalFullRankSolver (fullColumns)
open RationalLocalLattice (width_le)
open RegularWitness (partnerPrecision)
open TerminalLatticeSample (source_of_field frame_of_gram linear_gram_floor linear_distances
  paired_positive independentAt comparisonAt)
open TerminalReferenceGram (filling_bound)
open private RegularWitness.control from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorControl

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

theorem direct_control
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.frame.trace.columns)
    (full : Γ ⊢[PRAAx] fullColumns (w.selectedW S t D) w.maps.rows (w.selectedRank S t D)) :
    let e := (w.directFinal S t D).frame
    Γ ⊢[PRAAx] e.gramControl (w.selectedRank S t D) (w.directLower S t D) := by
  intro e
  let r := w.selectedRank S t D
  let T := w.measuredSize S t D
  let a := w.measuredUnits S t D
  have admissible := source_of_field a.measuredProfile a.frame.cut r (w.measured_units_input (Γ := Γ) S t D)
  have positive : Γ ⊢[PRAAx] le one (partnerPrecision e) :=
    paired_positive _ _ _ _ (le_trans (Common.one_le_succ _) (le_add_right _ _))
  exact RegularWitness.control (w.directProfile S t D) e r (w.directOffset S t D) (w.directLower S t D)
    (identity (succ T)) T (w.selectedW S t D) ⟨rfl,rfl⟩ rfl (w.direct_size S t D)
    (w.direct_stored S t D) (filling_bound e.trace.filling e.trace.rows e.trace.coordinates)
    hr.andE₂ (le_trans hr.andE₁ (width_le full)) admissible.andE₂.andE₂
    (le_refl one) (le_refl one) (le_refl one)
    (linear_gram_floor e.trace e.cut r e.u rfl (w.direct_rank S t D zero hr full))
    (linear_distances e.trace.generator e.u (w.direct_size S t D) positive)

#print axioms direct_control

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
