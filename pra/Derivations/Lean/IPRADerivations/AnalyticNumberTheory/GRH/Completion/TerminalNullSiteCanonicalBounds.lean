import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalRecords

/-! Derive the replay labels and the slot layout directly from the bounds on the selector lists. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open MinorSource (repeatSite subst_repeatSite)
open TerminalFillingKronecker (labelRange subst_labelRange)
open TerminalSourceFamilyTable (shape horizon columns rowColours columnColours tableSize
  subst_shape subst_horizon subst_columns subst_rowColours subst_columnColours subst_tableSize)
open TerminalSourceHeightWords (heightWord boundedHeights heightRadix decodedHeights
  height_word_bound height_decode_pack subst_heightWord subst_boundedHeights subst_decodedHeights)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight)
open ReplayLabel (singleColour sameColour subst_singleColour subst_sameColour)
open SourceCoefficientReductionCellDiagram (cellFits cell_inputs_valid cellDiagram cellFibres
  subst_cellDiagram subst_cellFibres)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid)
open TerminalBorderingColumns (input_column_count)
open MinorSite (count diagram subst_count subst_diagram)
open MinorSource (records subst_records)
open MinorAxis (setup siteLayout subst_siteLayout)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tableBounds (V m Q b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶
    columnBounds (entry (Syn.shift V) (var 0)) (Syn.shift m) (Syn.shift b))
ipra_subst tableBounds [Syn.subst_shift,Syn.shift_subst]

theorem table_bounds_at (V m Q b s : PTm n) (ok : Γ ⊢[PRAAx] tableBounds V m Q b)
    (hs : Γ ⊢[PRAAx] lt s Q) : Γ ⊢[PRAAx] columnBounds (entry V s) m b := by
  ipra_elim ok at s with [hs] using [tableBounds,subst_entry,subst_columnBounds]

theorem full_labelled (V m Q b s : PTm n) (ok : Γ ⊢[PRAAx] tableBounds V m Q b)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] labelled (fullRecords V m Q b) m s := by
  have h := table_bounds_at _ _ _ _ _ ok hs
  have e := full_record_fields V m Q b s hs
  have f := e.andE₂.andE₂
  have g := f.andE₂.andE₂
  dsimp only [labelled,Family.valid]
  ipra_rw [e.andE₁,e.andE₂.andE₁,f.andE₁,f.andE₂.andE₁,g.andE₁,g.andE₂] using
    [subst_cellDiagram,subst_sourceInputsValid]
  exact .andI (.eqRefl _) (.andI (cell_inputs_valid _ _ _ _ (full_level_lt _ _ _ h)
    (full_fits _ _ _ h)) (le_refl _))

theorem full_labels (V m Q b : PTm n) (ok : Γ ⊢[PRAAx] tableBounds V m Q b) :
    Γ ⊢[PRAAx] labels (fullRecords V m Q b) m Q := by
  unfold labels
  ipra_enter [hs] with [ok] using [subst_labelled,subst_fullRecords,subst_tableBounds]
  exact full_labelled _ _ _ _ _ ok hs

theorem full_slots (V m Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (ok : Γ ⊢[PRAAx] columnBounds V m b) :
    Γ ⊢[PRAAx] slotLayout Q b (repeatSite s (length V)) V (length V) := by
  unfold slotLayout
  ipra_enter [hj] with [hs,ok] using [subst_slotRecord,subst_length,subst_repeatSite,subst_columnBounds]
  ipra_rw [repeat_at _ _ _ hj] using [subst_slotRecord]
  exact .andI hs (column_bounds_at _ _ _ _ ok hj).andE₂

#print axioms table_bounds_at
#print axioms full_labelled
#print axioms full_labels
#print axioms full_slots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
