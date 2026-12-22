import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidencePair
import IPRADerivations.Foundations.PermutationTableSums

/-! Two matrices indexed by a site and a slot. The first records the actual
incident price at each site. The second charges each directed edge once
at its originating site. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry subst_sequence)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteData (p J M K A B E N r : PTm n) :=
  pairT (pairT (pairT p J) (pairT M K)) (pairT (pairT A B) (pairT (pairT E N) r))
ipra_subst siteData

def siteMatrix : PTm 3 :=
  let z := var 2
  let p := fstT (fstT z)
  let m := sndT (fstT z)
  let b := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  siteEntry (fstT p) (sndT p) (fstT m) (sndT m) (fstT b) (sndT b) (fstT e) (sndT e)
    (sndT (sndT (sndT z))) (var 0) (var 1)

def directedMatrix : PTm 3 :=
  let z := var 2
  let p := fstT (fstT z)
  let m := sndT (fstT z)
  let b := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  directedCost (fstT p) (sndT p) (fstT m) (sndT m) (fstT b) (fstT e) (sndT e) (var 0) (var 1)

theorem site_matrix_at (p J M K A B E N r s i : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB siteMatrix) s (pairT i (siteData p J M K A B E N r)) ≐
      siteEntry p J M K A B E N r s i := by
  rw [inst2_colB]
  ipra_eval [siteMatrix,siteData,subst_siteEntry]

theorem directed_matrix_at (p J M K A B E N r s a : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB directedMatrix) s (pairT a (siteData p J M K A B E N r)) ≐
      directedCost p J M K A E N s a := by
  rw [inst2_colB]
  ipra_eval [directedMatrix,siteData,subst_directedCost]

theorem site_row_at (p J M K A B E N r s i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB siteMatrix) i (pairT s (siteData p J M K A B E N r)) ≐
      siteEntry p J M K A B E N r s i := by
  rw [inst2_rowB]
  ipra_eval [siteMatrix,siteData,subst_siteEntry]

theorem directed_row_at (p J M K A B E N r s a : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB directedMatrix) a (pairT s (siteData p J M K A B E N r)) ≐
      directedCost p J M K A E N s a := by
  rw [inst2_rowB]
  ipra_eval [directedMatrix,siteData,subst_directedCost]

export LeanProofs.IPRA.Foundations.PermutationTables (site_reindex pair_reindex)

#print axioms site_matrix_at
#print axioms directed_matrix_at
#print axioms site_row_at
#print axioms directed_row_at
#print axioms pair_reindex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
