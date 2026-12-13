import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelDiagram

/-! The canonical single-colour diagram supplies the source half of the replay layout.
The remaining local data are the slot indices and their recorded heights. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalSourceFamilyTable (columns)
open TerminalBorderingColumns (input_column_count)
open MinorSite (count diagram prefixDiagram subst_prefixDiagram)
open MinorAxis (siteLayout subst_siteLayout subst_eField subst_qField subst_nField
  subst_mField subst_sField subst_vField)
open MinorSource (records repeatSite subst_repeatSite record_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem canonical_layout (D E V G C m Q b s c : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q)
    (canonical : Γ ⊢[PRAAx] diagram D s ≐ cellDiagram (tupleFamily D s).shape m c)
    (ok : Γ ⊢[PRAAx] singleColour (tupleFamily D s).shape m c (entry V s))
    (e : Γ ⊢[PRAAx] entry (entry E s) s ≐ labels m)
    (slots : Γ ⊢[PRAAx] slotLayout Q b (repeatSite s (count D s)) (entry V s) (count D s)) :
    Γ ⊢[PRAAx] siteLayout (entry (records D E V G C m Q b) s) (diagram D s) (count D s) := by
  have width : Γ ⊢[PRAAx] count D s ≐ columns (tupleFamily D s).shape :=
    input_column_count _ _ _ _ _
  have pr := canonical.eqTrans (cell_prefix _ _ _ _ _ _ ok e)
  ipra_rw [width.eqSymm] at pr using [subst_prefixDiagram,subst_repeatSite]
  have f := (MinorAxis.fields_at (Γ := Γ) zero (entry E s) G C m Q b (repeatSite s (count D s))
    (entry V s)).andE₂
  have g := f.andE₂.andE₂.andE₂
  have u := g.andE₂
  ipra_rw [record_at D E V G C m Q b s hs] using [subst_siteLayout]
  unfold MinorSource.record siteLayout
  ipra_rw [f.andE₁,g.andE₁,u.andE₁,u.andE₂.andE₁,u.andE₂.andE₂.andE₁,u.andE₂.andE₂.andE₂]
    using [subst_slotLayout,subst_prefixDiagram]
  exact .andI slots pr

#print axioms canonical_layout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
