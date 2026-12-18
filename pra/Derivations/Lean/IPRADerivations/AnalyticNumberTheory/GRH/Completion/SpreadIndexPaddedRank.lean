import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitFrame

/-! The computed degree-one table has full column rank on every
admissible orbit with a nonempty selected block of the stated size. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGaussianProduct (embeds)
open RationalPaddedBasis (completed)
open TerminalLatticeSample (referenceAt independentAt unit_lookup unit_embeds unit_rank)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

theorem padded_entries
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns) :
    let a := (w.padded S t D).linearBasis S t D
    let e := a.frame
    let r := w.orbit.selectedRank S t D
    let X := w.orbit.maps.target
    let v := w.orbit.frame.trace.columns
    Γ ⊢[PRAAx] embeds (completed (w.orbit.selectedBasis S t D) X r v)
      (referenceAt e.trace e.cut r zero zero) (X+v) v := by
  intro a e r X v
  have h := w.unitFrame.unit_cut (Γ := Γ) S t D rfl
  have d := unit_lookup e.trace.generator zero h.andE₂ h.andE₁
  rw [(w.unit_layout S t D).2.2.2.2.2]
  exact unit_embeds d (w.unit_stored S t D) hr.andE₁ hr.andE₂

theorem padded_rank (ho : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns) :
    Γ ⊢[PRAAx] (w.padded S t D).linearRank S t D := by
  let a := (w.padded S t D).linearBasis S t D
  have h := w.unitFrame.unit_cut (Γ := Γ) S t D rfl
  have d := unit_lookup a.frame.trace.generator zero h.andE₂ h.andE₁
  obtain ⟨rows,coords,classes,cols,rank,table⟩ := w.unit_layout S t D
  dsimp only [linearRank,independentAt]
  rw [rows,coords,classes,cols,rank,table]
  exact .andI (le_refl _) (.andI (le_refl _) (unit_rank d (w.unit_stored S t D)
    hr.andE₁ hr.andE₂ (w.selected_full S t D ho)))

#print axioms padded_entries
#print axioms padded_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
