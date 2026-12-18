import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.RewriteTactics

/-! # Addressing a segment of a sequence

A stored segment may be followed by additional entries without
changing its addresses. Prepending a list shifts all addresses by
its length. Both rules allow empty segments. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceComposition

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L o S i : PTm n}

def stores (L o S : PTm n) :=
  le (o + length S) (length L) ⋏
  Fm.all (lt (var 0) (length (Syn.shift S)) ⟶
    entry (Syn.shift L) (Syn.shift o + var 0) ≐ entry (Syn.shift S) (var 0))

ipra_subst stores [subst_entry,subst_length,Syn.subst_shift,Syn.shift_subst]

theorem stored_lt (h : Γ ⊢[PRAAx] stores L o S) (hi : Γ ⊢[PRAAx] lt i (length S)) :
    Γ ⊢[PRAAx] lt (o+i) (length L) :=
  lt_of_lt_of_le (add_lt_left o hi) h.andE₁

theorem stored_at (h : Γ ⊢[PRAAx] stores L o S) (hi : Γ ⊢[PRAAx] lt i (length S)) :
    Γ ⊢[PRAAx] entry L (o+i) ≐ entry S i := by
  have e := h.andE₂
  ipra_elim e at i with [hi] using [subst_entry]

theorem stores_self (L : PTm n) : Γ ⊢[PRAAx] stores L zero L := by
  refine .andI (le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)) ?_
  ipra_enter [_hi] using [subst_entry]
  exact entry_congr (.eqRefl _) (zero_add _)

/-- The offset of a segment inside a segment is the sum of the offsets. -/
theorem stores_trans {p T : PTm n} (h : Γ ⊢[PRAAx] stores L o S)
    (k : Γ ⊢[PRAAx] stores S p T) : Γ ⊢[PRAAx] stores L (o+p) T := by
  refine .andI (le_congr (add_assoc _ _ _).eqSymm (.eqRefl _)
    (le_trans (add_le_add_left o k.andE₁) h.andE₁)) ?_
  ipra_enter [hi] with [h,k] using [subst_stores,subst_entry,subst_length]
  exact (entry_congr (.eqRefl _) (add_assoc _ _ _)).eqTrans
    ((stored_at h (stored_lt k hi)).eqTrans (stored_at k hi))

theorem stores_prefix {T : PTm n} (h : Γ ⊢[PRAAx] stores L o S)
    (k : Γ ⊢[PRAAx] stores S zero T) : Γ ⊢[PRAAx] stores L o T := by
  have e := stores_trans h k
  ipra_rw [add_zero o] at e using [subst_stores]
  exact e

theorem stores_append (R : PTm n) (h : Γ ⊢[PRAAx] stores L o S) :
    Γ ⊢[PRAAx] stores (append L R) o S := by
  refine .andI (le_congr (.eqRefl _) (append_length L R).eqSymm
    (le_trans h.andE₁ (le_add_right _ _))) ?_
  ipra_enter [hi] with [h] using [subst_stores,subst_append,subst_entry,subst_length]
  exact (append_left (stored_lt h hi)).eqTrans (stored_at h hi)

theorem stores_prepend (P : PTm n) (h : Γ ⊢[PRAAx] stores L o S) :
    Γ ⊢[PRAAx] stores (append P L) (length P + o) S := by
  refine .andI (le_congr (add_assoc _ _ _).eqSymm (append_length P L).eqSymm
    (add_le_add_left _ h.andE₁)) ?_
  ipra_enter [hi] with [h] using [subst_stores,subst_append,subst_entry,subst_length]
  exact (entry_congr (.eqRefl _) (add_assoc _ _ _)).eqTrans
    ((append_right (stored_lt h hi)).eqTrans (stored_at h hi))

theorem stores_right (P S : PTm n) : Γ ⊢[PRAAx] stores (append P S) (length P) S := by
  have h := stores_prepend P (stores_self (Γ := Γ) S)
  ipra_rw [add_zero (length P)] at h using [subst_stores]
  exact h

#print axioms stores_trans
#print axioms stores_prefix
#print axioms stores_append
#print axioms stores_right

end LeanProofs.IPRA.Foundations.SequenceComposition
