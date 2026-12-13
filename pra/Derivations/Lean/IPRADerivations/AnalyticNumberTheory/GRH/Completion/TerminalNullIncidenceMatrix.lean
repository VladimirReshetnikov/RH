import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidencePermutation

/-! Two matrices indexed by a site and a slot. The first records the actual
incident price at each site. The second charges each directed edge once
at its originating site. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open TerminalNullChoice (deduction)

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

private def redirect (f : PTm 2) : PTm 2 :=
  inst2 f (entry (fstT (var 1)) (var 0)) (sndT (var 1))

private theorem redirect_at (f : PTm 2) (A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (redirect f) i (pairT A x) ≐ inst2 f (entry A i) x := by
  ipra_eval [redirect,subst_inst2]
  exact congrInst2 f (entry_congr (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

theorem pair_reindex (f g : PTm 2) (A B Q x y z : PTm n)
    (perm : Γ ⊢[PRAAx] sitePermutation A B Q)
    (mapped : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      inst2 f (var 0) (Syn.shift x) + inst2 f (entry (Syn.shift A) (var 0)) (Syn.shift y) ≐
        inst2 g (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF f) Q x + ap2 (sumF f) Q y ≐ ap2 (sumF g) Q z := by
  have shifted := site_reindex f (redirect f) A B Q y (pairT A y) perm (by
    ipra_enter [_hs]
    exact redirect_at _ _ _ _)
  refine (congrAdd (.eqRefl _) shifted.eqSymm).eqTrans ?_
  ipra_sum_lin on Q [hs]
  ipra_rw [redirect_at]
  exact mapped.allOpen.wk.impE hs

#print axioms site_matrix_at
#print axioms directed_matrix_at
#print axioms site_row_at
#print axioms directed_row_at
#print axioms pair_reindex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
