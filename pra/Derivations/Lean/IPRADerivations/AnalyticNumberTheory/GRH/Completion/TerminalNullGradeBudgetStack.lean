import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetSite

/-! Recover the actual selector list and repeated site at the
next step of the record stack. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSource (records subst_records record_at repeatSite sites subst_sites sites_succ
  targets subst_targets targets_succ width subst_width width_succ width_zero)
open MinorSite (count subst_count)
open MinorAxis (vField sField subst_vField subst_sField)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stacked (R W I L T D k : PTm n) :=
  total R W I L (sites T D k) (targets T D k) (width D k)
ipra_subst stacked

theorem stack_zero (R W I L T D : PTm n) : Γ ⊢[PRAAx] stacked R W I L T D zero ≐ zero := by
  unfold stacked
  ipra_rw [width_zero D] using [subst_total]
  exact total_empty _ _ _ _ _ _

theorem stack_succ (R W I L T D s : PTm n) :
    Γ ⊢[PRAAx] stacked R W I L T D (succ s) ≐ stacked R W I L T D s +
      total R W I L (sField (entry T s)) (vField (entry T s)) (count D s) := by
  unfold stacked
  ipra_rw [sites_succ T D s,targets_succ T D s,width_succ D s] using [subst_total]
  exact total_join _ _ _ _ _ _ _ _ _ _

theorem stack_record (R W I L D E V G C m Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    let T := records D E V G C m Q b
    Γ ⊢[PRAAx] stacked R W I L T D (succ s) ≐ stacked R W I L T D s +
      total R W I L (repeatSite s (count D s)) (entry V s) (count D s) := by
  intro T
  refine (stack_succ _ _ _ _ _ _ _).eqTrans (congrAdd (.eqRefl _) ?_)
  unfold T
  ipra_rw [record_at D E V G C m Q b s hs] using [subst_total,subst_vField,subst_sField]
  unfold MinorSource.record
  have e := (MinorAxis.fields_at (Γ := Γ) zero (entry E s) G C m Q b (repeatSite s (count D s))
    (entry V s)).andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  ipra_rw [e.andE₁,e.andE₂] using [subst_total]

#print axioms stack_zero
#print axioms stack_succ
#print axioms stack_record

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
