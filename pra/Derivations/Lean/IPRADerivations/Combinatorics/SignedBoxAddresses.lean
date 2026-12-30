import IPRADerivations.Combinatorics.SignedBoxBoundary
import IPRADerivations.Combinatorics.SignedBoxUnique

/-! # Exact enumeration of supported nonzero arrays

The canonical address uses the largest absolute entry and the
rank of the packed word. The converse applies to every choice
of natural representatives for the same signed data. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Combinatorics.SignedBoxShell

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)} {E : PTm 3} {f : ZB}
variable {H r s w v x i p t u : PTm n}

def represents (f : ZB) (H x r w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (two*H)) ⟶
    ZT.eq ⟨first (Syn.shift r) (Syn.shift w) (var 0),Syn.shift r⟩
      (f.val (var 0) (Syn.shift x)))

ipra_subst represents [two,ZT.eq,subst_first,ZB.val,subst_inst2]

theorem represents_at (h : Γ ⊢[PRAAx] represents f H x r w)
    (hi : Γ ⊢[PRAAx] lt i (two*H)) :
    Γ ⊢[PRAAx] ZT.eq ⟨first r w i,r⟩ (f.val i x) := by
  unfold represents at h
  ipra_elim h at i with [hi] using [ZT.eq,subst_first,ZB.val,subst_inst2,two]

theorem encode_represents (f : ZB) (H x : PTm n) :
    Γ ⊢[PRAAx] represents f H x (shell f H x) (encode f H x) := by
  unfold represents
  ipra_enter [hi] using [subst_shell,subst_encode,two]
  exact encode_at f _ _ _ hi

theorem common_entries (h : Γ ⊢[PRAAx] represents f H x r w)
    (e : Γ ⊢[PRAAx] represents f H x s v) :
    Γ ⊢[PRAAx] sameEntries (two*H) r w s v :=
  .allImpI (ZT.eq_trans h.allImpOpen (ZT.eq_symm e.allImpOpen))

theorem unique (ht : Γ ⊢[PRAAx] lt t (size E H r p))
    (hu : Γ ⊢[PRAAx] lt u (size E H s p))
    (h : Γ ⊢[PRAAx] represents f H x r (word E H r p t))
    (e : Γ ⊢[PRAAx] represents f H x s (word E H s p u)) :
    Γ ⊢[PRAAx] (r ≐ s) ⋏ (t ≐ u) :=
  address_unique ht hu (common_entries h e)

theorem at_position (E : PTm 3) (f : ZB) (H p x : PTm n)
    (hr : Γ ⊢[PRAAx] le one (shell f H x))
    (he : Γ ⊢[PRAAx] le one (inst3 E (encode f H x) (shell f H x) p)) :
    Γ ⊢[PRAAx] lt (position E f H p x) (size E H (shell f H x) p) ⋏
      represents f H x (shell f H x) (word E H (shell f H x) p (position E f H p x)) := by
  have h := position_spec E f H p x hr he
  refine .andI h.andE₁ ?_
  ipra_rw [h.andE₂] using [subst_represents]
  exact encode_represents f H x

theorem represented_nonzero (ht : Γ ⊢[PRAAx] lt t (size E H r p))
    (h : Γ ⊢[PRAAx] represents f H x r (word E H r p t)) :
    Γ ⊢[PRAAx] le one (shell f H x) := by
  have e := witness_spec ht
  exact le_trans (supported ht).andE₁
    (boundary_le e.andE₁ e.andE₂ (common_entries h (encode_represents f H x)))

#print axioms represents_at
#print axioms encode_represents
#print axioms common_entries
#print axioms unique
#print axioms at_position
#print axioms represented_nonzero

end LeanProofs.IPRA.Combinatorics.SignedBoxShell
