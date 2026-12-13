import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceJoin

/-! Gather site labels and selectors using the same column widths as the
combined filling. The prefix length does not depend on any assigned values. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSite (count subst_count)
open MinorAxis (sField vField subst_sField subst_vField)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stackStep (f : PTm 1) : PTm 3 :=
  let T := fstT (var 2)
  let D := sndT (var 2)
  let s := var 0
  join (var 1) (width D s) (inst1 f (entry T s)) (count D s)

def stack (f : PTm 1) (T D k : PTm n) :=
  ap2 (rec2 zero (stackStep f)) k (pairT T D)
ipra_subst stack

theorem stack_succ (f : PTm 1) (T D k : PTm n) :
    Γ ⊢[PRAAx] stack f T D (succ k) ≐
      join (stack f T D k) (width D k) (inst1 f (entry T k)) (count D k) := by
  refine (rec2_succ zero (stackStep f) k (pairT T D)).eqTrans ?_
  ipra_eval [stackStep,subst_join,subst_width,subst_count,subst_inst1,subst_entry]

def sites (T D k : PTm n) := stack (sField (var 0)) T D k
def targets (T D k : PTm n) := stack (vField (var 0)) T D k
ipra_subst sites
ipra_subst targets

theorem sites_succ (T D k : PTm n) :
    Γ ⊢[PRAAx] sites T D (succ k) ≐
      join (sites T D k) (width D k) (sField (entry T k)) (count D k) := by
  simpa only [sites,inst1,subst_sField,Syn.subst_var,Matrix.cons_val_zero] using
    stack_succ (Γ := Γ) (sField (var 0)) T D k

theorem targets_succ (T D k : PTm n) :
    Γ ⊢[PRAAx] targets T D (succ k) ≐
      join (targets T D k) (width D k) (vField (entry T k)) (count D k) := by
  simpa only [targets,inst1,subst_vField,Syn.subst_var,Matrix.cons_val_zero] using
    stack_succ (Γ := Γ) (vField (var 0)) T D k

#print axioms stack_succ
#print axioms sites_succ
#print axioms targets_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
