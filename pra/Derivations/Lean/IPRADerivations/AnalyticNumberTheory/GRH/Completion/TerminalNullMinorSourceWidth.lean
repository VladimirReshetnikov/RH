import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceBlocks

/-! The assembled rows have exactly the sum of the source column counts,
independent of the chosen word. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append subst_append
  append_left append_right append_length empty subst_empty empty_length)
open MinorSite (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def width (D k : PTm n) := ap2 (sumF (count (var 1) (var 0))) k D
ipra_subst width

theorem width_zero (D : PTm n) : Γ ⊢[PRAAx] width D zero ≐ zero := sum_zero _ _

theorem width_succ (D k : PTm n) :
    Γ ⊢[PRAAx] width D (succ k) ≐ width D k + count D k := by
  simpa only [width,subst_count,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
    sum_succ (Γ := Γ) (count (var 1) (var 0)) k D

theorem combined_length (T D B w k : PTm n) :
    Γ ⊢[PRAAx] length (combined T D B w k) ≐ width D k := by
  ipra_induct_upto k using [subst_length,subst_combined,subst_width]
  · exact ((congrFst (combined_zero _ _ _ _)).eqTrans empty_length).eqTrans (width_zero _).eqSymm
  · ipra_step [ih,hi] using [subst_length,subst_combined,subst_width]
    refine (congrFst (combined_succ _ _ _ _ _)).eqTrans ((append_length _ _).eqTrans ?_)
    exact (congrAdd ih (block_length _ _ _ _ _)).eqTrans (width_succ _ _).eqSymm

#print axioms width_zero
#print axioms width_succ
#print axioms combined_length

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
