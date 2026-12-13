import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramOccupied
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramMarking
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionCellDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource

/-! Any occupied source cell supplies a full rank rational filling.
The diagram width is the number of source columns, independent of
the profile row. No marking, minor expansion or fibre bound is input. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram cellFits
  cell_inputs_valid cell_filling_valid)
open SourceCoefficientReductionUniqueSource (source_search_result)
open TerminalBorderingColumns (columnCount input_column_count)
open TerminalSourceFamilyTable (familyAt tableSize subst_tableSize columns profile horizon)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceHeightWords (heightWord boundedHeights height_word_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (S q c : PTm n)

theorem fits_of_entry (t : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S q c))) :
    Γ ⊢[PRAAx] cellFits S q c := by
  unfold cellFits
  ipra_enter [hj] with [hc,ht] using [subst_length,subst_familyAt,subst_tableSize]
  exact column_fits _ _ _ _ _ hc ht hj

theorem full_of_fit (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (h : Γ ⊢[PRAAx] cellFits S q c) :
    Γ ⊢[PRAAx] full (cellDiagram S q c) (columns S) := by
  have e : Γ ⊢[PRAAx] columnCount (profile S zero c) ≐ columns S := input_column_count _ _ _ _ _
  have hs := source_search_result _ _ S zero c q (cell_inputs_valid S zero c q hc h)
  ipra_rw [e.eqSymm] using [subst_full,subst_cellDiagram]
  exact full_of_search _ _ (cell_filling_valid S zero c q h) hs

theorem full_of_cell (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    Γ ⊢[PRAAx] full (cellDiagram S q c) (columns S) :=
  full_of_fit S q c hc (fits_of_entry S q c zero hc ht)

theorem full_of_profile (H : PTm n)
    (h : Γ ⊢[PRAAx] boundedHeights (horizon S) (columns S) H) :
    let u := heightWord (horizon S) (columns S) H
    (Γ ⊢[PRAAx] le one (length (familyAt S q u))) →
    (Γ ⊢[PRAAx] full (cellDiagram S q u) (columns S)) :=
  full_of_cell S q _ (height_word_bound _ _ _ h)

#print axioms fits_of_entry
#print axioms full_of_fit
#print axioms full_of_cell
#print axioms full_of_profile

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
