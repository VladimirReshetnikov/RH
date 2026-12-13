import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelBudgetRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetPowers

/-! Read every used row directly at the selected site. The original slot layout bounds
its column height on the direction side and diagram validity bounds it on the input side. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SiteRead (labeledRows subst_labeledRows)
open TerminalBorderingSelectedLabel (pairedPrefix)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalDiagramRadix (diagram_radix_positive)
open TerminalBorderingColumns (input_column_count)
open MinorSite (count radix)
open MinorAxis (setup)
open MinorSource (records)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem change_matrix (F m h B W E r : PTm n) {Y Z : PTm n}
    (e : Γ ⊢[PRAAx] Y ≐ Z) (H : Γ ⊢[PRAAx] labeledRows F m Y h B W E r) :
    Γ ⊢[PRAAx] labeledRows F m Z h B W E r := by
  ipra_eqSubsts (labeledRows (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) : Fm PTm 8) with [.eqRefl F,.eqRefl m,e,.eqRefl h,.eqRefl B,.eqRefl W,
      .eqRefl E,.eqRefl r] from H using [subst_labeledRows]

variable (a : FamilyNetwork n)

theorem site_matrix (s : PTm n) (hs : Γ ⊢[PRAAx] lt s a.Q) :
    Γ ⊢[PRAAx] entry a.directions s ≐
      kroneckerRows a.p (siteShift a.J a.spacing s) (radix a.records s) a.degree a.m a.N zero := by
  refine (radix_site a.p a.J a.spacing (tupleRadices a.records a.Q) a.degree a.m a.N a.Q s hs).eqTrans ?_
  have rad : Γ ⊢[PRAAx] entry (tupleRadices a.records a.Q) s ≐ radix a.records s :=
    tuple_radix_at a.records a.Q s hs
  ipra_congr (kroneckerRows (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) zero : PTm 6)
    with [.eqRefl a.p,.eqRefl (siteShift a.J a.spacing s),rad,.eqRefl a.degree,.eqRefl a.m,
      .eqRefl a.N] using [subst_kroneckerRows]

theorem paired_rows (E s h : PTm n) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (pairs : Γ ⊢[PRAAx] pairedPrefix E (identity a.m) a.m)
    (hm : Γ ⊢[PRAAx] le h a.m) (hN : Γ ⊢[PRAAx] le h a.N) :
    Γ ⊢[PRAAx] labeledRows a.degree a.m (entry a.directions s) h (budget a s)
      (siteWeight a.p a.J a.spacing s) E (radix a.records s) :=
  change_matrix _ _ _ _ _ _ _ (site_matrix a s hs).eqSymm
    (kronecker_rows _ _ _ _ _ _ _ _ (le_of_lt (diagram_radix_positive _ _)) pairs hm hN)

theorem canonical_rows (E V G C b s j : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hj : Γ ⊢[PRAAx] lt j (count a.records s))
    (canonical : let f := a.family s
      Γ ⊢[PRAAx] f.diagram ≐ cellDiagram f.shape f.rank f.level)
    (ok : Γ ⊢[PRAAx] (a.family s).valid) (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hb : Γ ⊢[PRAAx] le b a.N) :
    Γ ⊢[PRAAx] labeledRows a.degree a.m (entry a.directions s)
      (sndT (entry (entry V s) j)) (budget a s) (siteWeight a.p a.J a.spacing s)
      (entry (entry E s) s) (radix a.records s) := by
  have pairs := canonical_pairs _ _ _ _ _ _ _ _ _ _ _ _ _ shape hs hj canonical
    (lt_congr (.eqRefl j) (input_column_count _ _ _ _ _) hj) limited
  have fits := MinorAxis.fits_of_prefix _ _ _ _ _ _ (record_prefix _ _ _ _ _ _ _ _ _ shape hs)
    ok.andE₂.andE₁
  have layout := MinorBudget.records_layout _ _ _ _ _ _ _ _ _ shape hs
  have slot := MinorSubst.layout_at _ _ _ _ _ _ layout hj
  exact paired_rows a _ s _ hs pairs (MinorSubst.fits_at _ _ _ _ fits hj)
    (le_trans (le_of_lt slot.andE₂.andE₁) hb)

#print axioms site_matrix
#print axioms paired_rows
#print axioms canonical_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
