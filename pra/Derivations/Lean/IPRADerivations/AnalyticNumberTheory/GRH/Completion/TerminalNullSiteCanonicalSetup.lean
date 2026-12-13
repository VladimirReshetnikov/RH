import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalBounds

/-! The records from the supplied selectors have exactly the prefix layout required at every site. -/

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

theorem full_layout (V m Q b G C s : PTm n) (ok : Γ ⊢[PRAAx] tableBounds V m Q b)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    let D := fullRecords V m Q b
    let T := records D (fullLabels m Q) V G C m Q b
    Γ ⊢[PRAAx] siteLayout (entry T s) (diagram D s) (count D s) := by
  intro D T
  have h := table_bounds_at _ _ _ _ _ ok hs
  have e := full_record_fields V m Q b s hs
  have w := full_count V m Q b s hs
  refine ReplayLabel.canonical_layout D (fullLabels m Q) V G C m Q b s (fullLevel (entry V s) b)
    hs ?_ ?_ (full_label_at m Q s hs) ?_
  · unfold D
    ipra_rw [e.andE₂.andE₂.andE₁] using [subst_cellDiagram]
    exact e.andE₁
  · unfold D
    ipra_rw [e.andE₂.andE₂.andE₁] using [subst_singleColour]
    exact full_single _ _ _ h
  · unfold D
    ipra_rw [w] using [subst_repeatSite,subst_slotLayout]
    exact full_slots _ _ _ _ _ hs h

theorem full_setup (V m Q b G C : PTm n) (ok : Γ ⊢[PRAAx] tableBounds V m Q b) :
    let D := fullRecords V m Q b
    Γ ⊢[PRAAx] setup (records D (fullLabels m Q) V G C m Q b) D Q := by
  dsimp only [setup]
  ipra_enter [hs] with [ok] using [subst_tableBounds,subst_siteLayout,subst_records,subst_fullRecords,
    subst_fullLabels,subst_diagram,subst_count,subst_entry]
  exact full_layout _ _ _ _ _ _ _ ok hs

#print axioms full_layout
#print axioms full_setup

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
