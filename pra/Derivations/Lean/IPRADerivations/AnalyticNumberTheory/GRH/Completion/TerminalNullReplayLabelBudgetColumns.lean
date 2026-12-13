import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionRows

/-! A uniform bound and the direction identities for all columns of a local filling. -/

set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteRows (F m U B W E r D S V : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶ labeledRows (Syn.shift F) (Syn.shift m)
    (entry (Syn.shift U) (entry (Syn.shift S) (var 0))) (sndT (entry (Syn.shift V) (var 0)))
    (Syn.shift B) (Syn.shift W) (entry (Syn.shift E) (entry (Syn.shift S) (var 0))) (Syn.shift r))
ipra_subst siteRows [Syn.subst_shift,Syn.shift_subst]

theorem site_rows_at (F m U B W E r D S V j : PTm n)
    (rows : Γ ⊢[PRAAx] siteRows F m U B W E r D S V) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] labeledRows F m (entry U (entry S j)) (sndT (entry V j))
      B W (entry E (entry S j)) r := by
  ipra_elim rows at j with [hj] using [siteRows,subst_labeledRows,subst_entry]

#print axioms site_rows_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
