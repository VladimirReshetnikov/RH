import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.SignedLexEntries

/-! # Shortening and extending signed comparisons

An established order survives appending two more entries if
those entries are ordered whenever the old prefixes agree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedLex

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : ZT 2} {X Y Z d i j : PTm n}

theorem agree_zero (f : ZT 2) (X Y : PTm n) : Γ ⊢[PRAAx] agree f X Y zero := by
  unfold agree
  ipra_enter [hi] using [subst_same]
  exact lt_zero_absurd _ hi

theorem agree_cut (h : Γ ⊢[PRAAx] agree f X Y d) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] agree f X Y i := by
  unfold agree
  ipra_enter [hj] with [h,hi] using [subst_agree,subst_same]
  exact agree_at h (lt_of_lt_of_le hj hi)

theorem lex_cut (h : Γ ⊢[PRAAx] lex f X Y d) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] lex f X Y i := by
  unfold lex
  ipra_enter [hj,eq] with [h,hi] using [subst_lex,subst_agree,subst_weak]
  exact lex_at h (lt_of_lt_of_le hj hi) eq

theorem agree_succ (h : Γ ⊢[PRAAx] agree f X Y d) (e : Γ ⊢[PRAAx] same f X Y d) :
    Γ ⊢[PRAAx] agree f X Y (succ d) := by
  unfold agree
  ipra_enter [hi] with [h,e] using [subst_agree,subst_same]
  ipra_cases lt_or_eq_of_le (Common.le_of_lt_succ hi) as [lt,eq] with [h,e]
  · exact agree_at h lt
  · ipra_rw [eq] using [subst_same]
    exact e

theorem lex_succ (h : Γ ⊢[PRAAx] lex f X Y d)
    (e : Γ ⊢[PRAAx] agree f X Y d ⟶ weak f X Y d) :
    Γ ⊢[PRAAx] lex f X Y (succ d) := by
  unfold lex
  ipra_enter [hi,s] with [h,e] using [subst_lex,subst_agree,subst_weak]
  ipra_cases lt_or_eq_of_le (Common.le_of_lt_succ hi) as [lt,eq] with [h,e,s]
  · exact lex_at h lt s
  · ipra_rw [eq] using [subst_weak]
    exact e.impE (by ipra_rw [eq.eqSymm] using [subst_agree]; exact s)

#print axioms agree_zero
#print axioms agree_cut
#print axioms lex_cut
#print axioms agree_succ
#print axioms lex_succ

end LeanProofs.IPRA.Foundations.SignedLex
