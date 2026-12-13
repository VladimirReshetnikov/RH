import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelBudgetAll
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionFields

/-! Supply the local row certificate with the exact selector and target fields used
by the replay polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SiteRead (siteRows subst_siteRows record_fields)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open MinorSite (count radix)
open MinorSource (records)
open MinorAxis (setup sField vField)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem canonical_site_rows (a : FamilyNetwork n) (E V G C b s : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hs : Γ ⊢[PRAAx] lt s a.Q)
    (canonical : let f := a.family s
      Γ ⊢[PRAAx] f.diagram ≐ cellDiagram f.shape f.rank f.level)
    (ok : Γ ⊢[PRAAx] (a.family s).valid) (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hb : Γ ⊢[PRAAx] le b a.N) :
    let t := entry (records a.records E V G C a.m a.Q b) s
    Γ ⊢[PRAAx] siteRows a.degree a.m a.directions (budget a s) (siteWeight a.p a.J a.spacing s)
      (entry E s) (radix a.records s) (count a.records s) (sField t) (vField t) := by
  dsimp only
  have fields := (record_fields a.records E V G C a.m a.Q b s hs).andE₂
  ipra_rw [fields.andE₁,fields.andE₂] using [subst_siteRows]
  exact repeated_site_rows a E V G C b s shape hs canonical ok limited hb

#print axioms canonical_site_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
