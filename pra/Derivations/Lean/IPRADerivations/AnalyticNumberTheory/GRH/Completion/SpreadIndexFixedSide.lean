import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFixedOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearSide
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearRank

/-! # A common Gram estimate for all observation precisions

The table and the selected rank are fixed before choosing logarithm
precision and Gram height. The only two bounds are for the determinant
of its selected Gram block and the lengths of its auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (referenceAt origin_at_zero)
open TerminalRateAccount (Radii)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1) (b : Radii) (K U : PTm 1)

def fixedSide :=
  let a := w.linearBasis S t D
  let e := a.frame
  let r := a.selectedRank S t D
  TerminalGramCompletion.side one (referenceAt e.trace e.cut r zero zero)
    (e.trace.rows*e.trace.classes) e.trace.columns r zero b.selected b.short

theorem linear_side_iff_fixed :
    (Γ ⊢[PRAAx] (w.withRadii S t b K).linearSide S t D K U) ↔
    (Γ ⊢[PRAAx] w.fixedSide S t D b) := by
  let a := w.linearBasis S t D
  let v := ((w.withRadii S t b K).linearFrame S t D U).quotedSelection S t D K
  obtain ⟨trace,cut,rank⟩ := w.linear_selection S t D b K U
  dsimp only [linearSide]
  rw [trace,cut,rank]
  exact origin_at_zero a.frame.trace a.frame.cut (a.selectedRank S t D) v.frame.u v.frame.margin rfl

theorem linear_side_of_fixed (h : Γ ⊢[PRAAx] w.fixedSide S t D b) :
    Γ ⊢[PRAAx] (w.withRadii S t b K).linearSide S t D K U :=
  (w.linear_side_iff_fixed S t D b K U).mpr h

theorem linear_sides_of_fixed
    (hr : Γ ⊢[PRAAx] le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.fixedSide S t D b) :
    Γ ⊢[PRAAx] ((w.withRadii S t b K).linearFrame S t D U).quoteSides S t D K :=
  (w.withRadii S t b K).linear_sides S t D K U hr (w.linear_side_of_fixed S t D b K U h)

#print axioms linear_side_iff_fixed
#print axioms linear_sides_of_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
