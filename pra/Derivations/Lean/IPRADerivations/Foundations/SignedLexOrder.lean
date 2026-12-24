import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Foundations.SignedLexPrefix

/-! # Totality and antisymmetry of lexicographic comparison

A tie on the old prefix allows the new coordinate to decide.
Otherwise appending a coordinate cannot change the earlier decision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedLex

open_ipra
open LeanProofs.IPRA.IntOrder (zle_antisym zle_total)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : ZT 2} {X Y Z d i j : PTm n}

theorem agree_symm (h : Γ ⊢[PRAAx] agree f X Y d) :
    Γ ⊢[PRAAx] agree f Y X d := by
  unfold agree
  ipra_enter [hi] with [h] using [subst_agree,subst_same]
  exact ZT.eq_symm (agree_at h hi)

theorem agree_refl (f : ZT 2) (X d : PTm n) :
    Γ ⊢[PRAAx] agree f X X d := by
  unfold agree
  ipra_enter [_hi] using [subst_same]
  exact ZT.eq_refl _

theorem lex_of_agree (h : Γ ⊢[PRAAx] agree f X Y d) :
    Γ ⊢[PRAAx] lex f X Y d := by
  unfold lex
  ipra_enter [hi,_eq] with [h] using [subst_agree,subst_weak]
  exact le_congr (.eqRefl _) (agree_at h hi) (le_refl _)

theorem lex_refl (f : ZT 2) (X d : PTm n) :
    Γ ⊢[PRAAx] lex f X X d :=
  lex_of_agree (agree_refl f X d)

private theorem total_succ (h : Γ ⊢[PRAAx] lex f X Y d ⋎ lex f Y X d) :
    Γ ⊢[PRAAx] lex f X Y (succ d) ⋎ lex f Y X (succ d) := by
  ipra_cases agree_dec f X Y d as [e,ne] with [h]
  · ipra_cases zle_total (entry f X d) (entry f Y d) as [lt,gt] with [e]
    · exact .orI₁ (lex_succ (lex_of_agree e) (.impI lt.wk))
    · exact .orI₂ (lex_succ (lex_of_agree (agree_symm e)) (.impI gt.wk))
  · ipra_cases h as [lt,gt] with [ne]
    · exact .orI₁ (lex_succ lt (.impI (.botE _ (ne.wk.impE Prf.hyp0))))
    · exact .orI₂ (lex_succ gt (.impI (.botE _ (ne.wk.impE (agree_symm Prf.hyp0)))))

theorem lex_total (f : ZT 2) (X Y d : PTm n) :
    Γ ⊢[PRAAx] lex f X Y d ⋎ lex f Y X d := by
  ipra_binduct d using [subst_lex]
  · exact .orI₁ (lex_of_agree (agree_zero _ _ _))
  · exact total_succ Prf.hyp0

private theorem antisymm_succ
    (h : Γ ⊢[PRAAx] lex f X Y d ⋏ lex f Y X d ⟶ agree f X Y d)
    (both : Γ ⊢[PRAAx] lex f X Y (succ d) ⋏ lex f Y X (succ d)) :
    Γ ⊢[PRAAx] agree f X Y (succ d) := by
  have eq := h.impE (.andI (lex_cut both.andE₁ (le_succ_self d)) (lex_cut both.andE₂ (le_succ_self d)))
  exact agree_succ eq (zle_antisym (lex_at both.andE₁ (le_refl _) eq)
    (lex_at both.andE₂ (le_refl _) (agree_symm eq)))

theorem lex_antisymm (h : Γ ⊢[PRAAx] lex f X Y d) (k : Γ ⊢[PRAAx] lex f Y X d) :
    Γ ⊢[PRAAx] agree f X Y d := by
  suffices r : Γ ⊢[PRAAx] lex f X Y d ⋏ lex f Y X d ⟶ agree f X Y d from
    r.impE (.andI h k)
  ipra_binduct d using [subst_lex,subst_agree]
  · exact .impI (agree_zero _ _ _)
  · exact .impI (antisymm_succ Prf.hyp0.wk Prf.hyp0)

#print axioms agree_symm
#print axioms agree_refl
#print axioms lex_of_agree
#print axioms lex_refl
#print axioms lex_total
#print axioms lex_antisymm

end LeanProofs.IPRA.Foundations.SignedLex
