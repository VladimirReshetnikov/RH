import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalSetup

/-! Instantiate the family data of a network from its selector lists. The same bounds supply network validity, labels and layout. -/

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
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fullNetwork (a : FamilyNetwork n) (V b : PTm n) : FamilyNetwork n :=
  { a with records := fullRecords V a.m a.Q b }

theorem full_horizon (V m Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] horizon (tupleFamily (fullRecords V m Q b) s).shape ≐ b := by
  ipra_rw [(full_record_fields V m Q b s hs).andE₂.andE₂.andE₁] using [subst_horizon]
  exact (full_extent (entry V s) m b).andE₁

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1) (V b : PTm 1)

theorem full_valid (ok : tableBounds V a.m a.Q b ∈ theory M x) (hb : le b a.N ∈ theory M x) :
    (fullNetwork a V b).valid (theory M x) := by
  intro s hs
  have ctx := prepend ok (prepend hb (prepend hs (by simp [Uses] : Uses (theory M x) [])))
  have f := (full_labelled V a.m a.Q b s (item ctx 0) (item ctx 2)).andE₂
  have h := full_horizon V a.m a.Q b s (item ctx 2)
  exact ⟨close (maximal M x) ctx f.andE₁,close (maximal M x) ctx f.andE₂,
    close (maximal M x) ctx (le_congr h.eqSymm (.eqRefl _) (item ctx 1))⟩

theorem full_network (G C : PTm 1) (ok : tableBounds V a.m a.Q b ∈ theory M x)
    (hb : le b a.N ∈ theory M x) :
    let A := fullNetwork a V b
    let T := records A.records (fullLabels A.m A.Q) V G C A.m A.Q b
    A.valid (theory M x) ∧ labels A.records A.m A.Q ∈ theory M x ∧ setup T A.records A.Q ∈ theory M x := by
  intro A T
  have ctx := prepend ok (by simp [Uses] : Uses (theory M x) [])
  exact ⟨full_valid a V b ok hb,close (maximal M x) ctx (full_labels _ _ _ _ (item ctx 0)),
    close (maximal M x) ctx (full_setup _ _ _ _ G C (item ctx 0))⟩

#print axioms full_horizon
#print axioms full_valid
#print axioms full_network

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
