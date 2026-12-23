import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceDistinct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteChargeSum

/-! # A surviving word certifies the row bounds of the whole filling

The original label and height bounds supply the first two conditions.
One nonzero coefficient supplies distinct labels at every column,
independently of the mark table. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open MinorBudget (usableColumns subst_usableColumns subst_usableColumn)
open MinorSource (live subst_live no_rep_of_live)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem usable_of_live (M : PTm n) {E V G C m Q N w d e : PTm n}
    (bounds : Γ ⊢[PRAAx] tableBounds V m Q N)
    (h : Γ ⊢[PRAAx] live (fullRecords V m Q N) E V G C m Q N w d e) :
    Γ ⊢[PRAAx] usable M V Q N := by
  unfold usable
  ipra_enter [hs] with [bounds,h] using [subst_usableColumns,subst_live,subst_tableBounds,
    subst_fullRecords,subst_length,subst_entry]
  unfold usableColumns
  ipra_enter [hc] with [bounds,h,hs] using [subst_usableColumn,subst_live,subst_tableBounds,
    subst_fullRecords,subst_length,subst_entry]
  have row := table_bounds_at _ _ _ _ _ bounds hs
  have fit := (column_bounds_at _ _ _ _ row hc).andE₂
  have distinct := no_rep_of_live h hs
    (lt_congr (.eqRefl _) (full_count _ _ _ _ _ hs).eqSymm hc)
  exact .andI fit.andE₁ (.andI fit.andE₂ (.impI (.impI distinct.wk.wk)))

#print axioms usable_of_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
