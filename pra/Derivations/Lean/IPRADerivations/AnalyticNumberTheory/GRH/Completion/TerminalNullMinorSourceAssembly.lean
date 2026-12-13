import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceStack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceSplit

/-! At the global slot assignment, adding one site multiplies by its
complete local determinant product. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (sField vField subst_sField subst_vField)
open MinorSite (count subst_count)
open GaussianRationalHorner (qmul subst_qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def through (T D x N k : PTm n) := slots x N (sites T D k) (targets T D k) (width D k)
ipra_subst through

def piece (T D x N s : PTm n) :=
  slots x N (sField (entry T s)) (vField (entry T s)) (count D s)
ipra_subst piece

theorem through_zero (T D x N : PTm n) :
    Γ ⊢[PRAAx] through T D x N zero ≐ GaussianRationalSyntheticDivision.qone := by
  unfold through
  ipra_rw [width_zero D] using [subst_slots]
  exact GaussianRationalFiniteProduct.product_zero _ _

theorem through_succ (T D x N s : PTm n) :
    Γ ⊢[PRAAx] through T D x N (succ s) ≐ qmul (through T D x N s) (piece T D x N s) := by
  unfold through
  ipra_rw [width_succ D s,sites_succ T D s,targets_succ T D s] using [subst_slots]
  exact slots_join _ _ _ _ _ _ _ _

#print axioms through_zero
#print axioms through_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
