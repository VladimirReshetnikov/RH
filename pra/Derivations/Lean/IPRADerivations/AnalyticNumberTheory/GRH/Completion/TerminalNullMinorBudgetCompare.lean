import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetRegroup

/-! Sum a local budget without rounding or first dividing by the
common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_sum_le (A B : PTm 2) (L R N y t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift L * inst2 A (var 0) (Syn.shift y)) (Syn.shift R * inst2 B (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] le (L * ap2 (sumF A) N y) (R * ap2 (sumF B) N t) := by
  ipra_induct_upto N (le_QF _ _)
  · ipra_rw [sum_zero,sum_zero,mul_zero,mul_zero]
    exact le_refl _
  · ipra_step [ih,hi]
    ipra_rw [sum_succ',sum_succ',mul_add,mul_add]
    exact Common.add_le_add ih (h.allOpen.wk.wk.impE hi)

variable {M : PRAModel} {x : M.V}

theorem sum_le_model (g : Generated M x) (A B : PTm 2) (L R N y t : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      le (L * inst2 A i y) (R * inst2 B i t) ∈ theory M x) :
    le (L * ap2 (sumF A) N y) (R * ap2 (sumF B) N t) ∈ theory M x := by
  have f : Fm.all (lt (var 0) (Syn.shift N) ⟶ le
      (Syn.shift L * inst2 A (var 0) (Syn.shift y)) (Syn.shift R * inst2 B (var 0) (Syn.shift t)))
      ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_le,PTm.subst_mul,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact h
  have ctx := prepend f (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (scaled_sum_le A B L R N y t (item ctx 0))

#print axioms scaled_sum_le
#print axioms sum_le_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
