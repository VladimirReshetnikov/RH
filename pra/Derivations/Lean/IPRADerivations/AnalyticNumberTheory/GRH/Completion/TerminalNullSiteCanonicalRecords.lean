import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalFibres

/-! Build the family records and the common table of paired labels from the selected columns. -/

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

def fullRecord (V m b : PTm n) :=
  let S := fullShape V m b
  let c := fullLevel V b
  tupleRecord (cellDiagram S m c) (cellFibres S m) S m c m
ipra_subst fullRecord

def fullRecordBody : PTm 2 :=
  let t := sndT (var 1)
  fullRecord (entry (fstT (var 1)) (var 0)) (fstT t) (sndT t)

def fullRecords (V m Q b : PTm n) :=
  sequence fullRecordBody Q (pairT V (pairT m b))
ipra_subst fullRecords

def fullLabels (m Q : PTm n) :=
  repeatSite (repeatSite (ReplayLabel.labels m) Q) Q
ipra_subst fullLabels [ReplayLabel.subst_labels]

theorem full_label_at (m Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (entry (fullLabels m Q) s) s ≐ ReplayLabel.labels m :=
  (entry_congr (repeat_at _ _ _ hs) (.eqRefl s)).eqTrans (repeat_at _ _ _ hs)

theorem full_record_at (V m Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (fullRecords V m Q b) s ≐ fullRecord (entry V s) m b := by
  refine (sequence_decode fullRecordBody hs).eqTrans ?_
  ipra_eval [fullRecordBody,subst_fullRecord,subst_entry]

theorem full_record_fields (V m Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    let f := tupleFamily (fullRecords V m Q b) s
    let S := fullShape (entry V s) m b
    let c := fullLevel (entry V s) b
    Γ ⊢[PRAAx] f.diagram ≐ cellDiagram S m c ⋏ (f.fibres ≐ cellFibres S m ⋏
      (f.shape ≐ S ⋏ (f.rows ≐ m ⋏ (f.level ≐ c ⋏ f.rank ≐ m)))) :=
  tuple_family_record _ _ _ _ _ _ _ _ (full_record_at _ _ _ _ _ hs)

theorem full_count (V m Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] count (fullRecords V m Q b) s ≐ length (entry V s) := by
  have h := (full_record_fields V m Q b s hs).andE₂.andE₂.andE₁
  have w : Γ ⊢[PRAAx] count (fullRecords V m Q b) s ≐
      columns (tupleFamily (fullRecords V m Q b) s).shape := input_column_count _ _ _ _ _
  ipra_rw [w,h] using [subst_columns]
  exact (full_extent (entry V s) m b).andE₂

#print axioms full_label_at
#print axioms full_record_at
#print axioms full_record_fields
#print axioms full_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
