import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelBudgetSite
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelBudgetColumns

/-! For canonical source diagrams the exponent bounds and direction readbacks hold
simultaneously over the selected columns, even for an empty list. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SiteRead (siteRows labeledRows subst_labeledRows)
open TerminalSourceFamilyTable (columns subst_columns)
open TerminalBorderingColumns (input_column_count)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalDiagramRadix (diagram_radix_positive)
open MinorSite (diagram subst_diagram count subst_count radix)
open MinorSource (records subst_records repeatSite subst_repeatSite repeat_belongs)
open MinorAxis (setup subst_setup)
open MinorSubst (fitsSource subst_fitsSource)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem repeated (s r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (repeatSite s r) j ≐ s := by
  ipra_elim (repeat_belongs s r) at j with [hj] using [MinorSource.belongs,subst_entry]

theorem rectangular_rows (D E V G C m Q b A q c s F N U p J r : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (canonical : Γ ⊢[PRAAx] diagram D s ≐ cellDiagram A q c)
    (width : Γ ⊢[PRAAx] count D s ≐ columns A) (limited : Γ ⊢[PRAAx] le q m)
    (fit : Γ ⊢[PRAAx] fitsSource m (entry V s) (count D s)) (hb : Γ ⊢[PRAAx] le b N)
    (pos : Γ ⊢[PRAAx] le one r)
    (matrix : Γ ⊢[PRAAx] entry U s ≐ kroneckerRows p J r F m N zero) :
    Γ ⊢[PRAAx] siteRows F m U (pw p J * pw r (pairT m N)) (pw p J) (entry E s) r
      (count D s) (repeatSite s (count D s)) (entry V s) := by
  unfold siteRows
  ipra_enter [hj] with [shape,hs,canonical,width,limited,fit,hb,pos,matrix] using
    [subst_setup,subst_records,subst_count,subst_diagram,subst_cellDiagram,subst_columns,
      subst_repeatSite,subst_fitsSource,subst_kroneckerRows,subst_entry]
  ipra_scope j sh Δ shifting [s]
  have pairs := canonical_pairs _ _ _ _ _ _ _ _ _ _ _ _ _ shape hs hj canonical
    (lt_congr (.eqRefl _) width hj) limited
  have layout := MinorBudget.records_layout _ _ _ _ _ _ _ _ _ shape hs
  have slot := MinorSubst.layout_at _ _ _ _ _ _ layout hj
  ipra_rw [repeated s' _ j hj,matrix] using [subst_labeledRows,subst_entry]
  exact kronecker_rows _ _ _ _ _ _ _ _ pos pairs (MinorSubst.fits_at _ _ _ _ fit hj)
    (le_trans (le_of_lt slot.andE₂.andE₁) hb)

theorem repeated_site_rows (a : FamilyNetwork n) (E V G C b s : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hs : Γ ⊢[PRAAx] lt s a.Q)
    (canonical : let f := a.family s
      Γ ⊢[PRAAx] f.diagram ≐ cellDiagram f.shape f.rank f.level)
    (ok : Γ ⊢[PRAAx] (a.family s).valid) (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hb : Γ ⊢[PRAAx] le b a.N) :
    Γ ⊢[PRAAx] siteRows a.degree a.m a.directions (budget a s) (siteWeight a.p a.J a.spacing s)
      (entry E s) (radix a.records s) (count a.records s)
      (repeatSite s (count a.records s)) (entry V s) := by
  have fit := MinorAxis.fits_of_prefix _ _ _ _ _ _ (record_prefix _ _ _ _ _ _ _ _ _ shape hs)
    ok.andE₂.andE₁
  exact rectangular_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape hs canonical
    (input_column_count _ _ _ _ _) limited fit hb (le_of_lt (diagram_radix_positive _ _))
    (site_matrix a s hs)

#print axioms rectangular_rows
#print axioms repeated_site_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
