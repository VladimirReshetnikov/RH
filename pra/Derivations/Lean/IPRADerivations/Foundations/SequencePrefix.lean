import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Foundations.MasterCertificate

/-! # Inducting on agreement of two sequence prefixes

A recurrence may read any earlier entry. To prove uniqueness through
a given index it suffices to compare the initial entries and propagate
equality of the entire prefix to the next entry.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.SequencePrefix

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameThrough (A B m : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))
ipra_subst sameThrough [subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem same_through_at {A B m i : PTm n}
    (rows : Γ ⊢[PRAAx] sameThrough A B m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] entry A i ≐ entry B i := by
  ipra_elim rows at i with [hi] using [sameThrough,subst_entry]

/-- Use a strict bound for the bounded induction rule. -/
private def belowSucc (A B m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))
ipra_subst belowSucc [subst_entry,Syn.subst_shift,Syn.shift_subst]

private theorem through_of_below {A B m : PTm n} (h : Γ ⊢[PRAAx] belowSucc A B m) :
    Γ ⊢[PRAAx] sameThrough A B m := by
  unfold sameThrough
  ipra_enter [hi] using [subst_entry]
  exact h.allOpen.wk.impE (Common.lt_succ_of_le hi)

private theorem extend_prefix {A B m : PTm n} (prior : Γ ⊢[PRAAx] sameThrough A B m)
    (last : Γ ⊢[PRAAx] entry A (succ m) ≐ entry B (succ m)) :
    Γ ⊢[PRAAx] belowSucc A B (succ m) := by
  unfold belowSucc
  ipra_enter [hj] with [prior,last] using [subst_sameThrough,subst_entry]
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hj)) as [small,eq] with [prior,last]
  · exact same_through_at prior (Common.le_of_lt_succ small)
  · ipra_rw [eq] using [subst_entry]
    exact last

theorem same_through_induct (A B m : PTm n)
    (init : Γ ⊢[PRAAx] entry A zero ≐ entry B zero)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      sameThrough (Syn.shift A) (Syn.shift B) (var 0) ⟶
      entry (Syn.shift A) (succ (var 0)) ≐ entry (Syn.shift B) (succ (var 0)))) :
    Γ ⊢[PRAAx] sameThrough A B m := by
  apply through_of_below
  ipra_binduct_upto m using [subst_belowSucc]
  · unfold belowSucc
    ipra_enter [hi] with [init] using [subst_entry]
    ipra_rw [le_antisymm (Common.le_of_lt_succ hi) (zero_le _)] using [subst_entry]
    exact init
  · ipra_step [ih,hi] using [subst_belowSucc]
    have prior := through_of_below ih
    exact extend_prefix prior ((step.allOpen.wk2.impE hi).impE prior)

#print axioms subst_sameThrough
#print axioms same_through_at
#print axioms same_through_induct

end LeanProofs.IPRA.Foundations.SequencePrefix
