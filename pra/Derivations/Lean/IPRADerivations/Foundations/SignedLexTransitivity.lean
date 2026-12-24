import IPRADerivations.Foundations.SignedLexOrder

/-! # Transitivity of lexicographic order on signed entries

If X ≤ Y ≤ Z and X and Z agree below i, antisymmetry on that
prefix makes Y agree there as well. Thus both comparisons
apply at i. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedLex

open_ipra
open LeanProofs.IPRA.IntOrder (zle_trans zle_congr_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : ZT 2} {X Y Z d i j : PTm n}

theorem agree_trans (h : Γ ⊢[PRAAx] agree f X Y d) (k : Γ ⊢[PRAAx] agree f Y Z d) :
    Γ ⊢[PRAAx] agree f X Z d := by
  unfold agree
  ipra_enter [hi] with [h,k] using [subst_agree,subst_same]
  exact ZT.eq_trans (agree_at h hi) (agree_at k hi)

theorem lex_of_lex_of_agree (h : Γ ⊢[PRAAx] lex f X Y d) (k : Γ ⊢[PRAAx] agree f Y Z d) :
    Γ ⊢[PRAAx] lex f X Z d := by
  unfold lex
  ipra_enter [hi,eq] with [h,k] using [subst_lex,subst_agree,subst_weak]
  have xy := agree_trans eq (agree_symm (agree_cut k (le_of_lt hi)))
  exact zle_congr_eq (ZT.eq_refl _) (agree_at k hi) (lex_at h hi xy)

theorem lex_trans (h : Γ ⊢[PRAAx] lex f X Y d) (k : Γ ⊢[PRAAx] lex f Y Z d) :
    Γ ⊢[PRAAx] lex f X Z d := by
  unfold lex
  ipra_enter [hi,eq] with [h,k] using [subst_lex,subst_agree,subst_weak]
  have xy := lex_antisymm (lex_cut h (le_of_lt hi))
    (lex_of_lex_of_agree (lex_cut k (le_of_lt hi)) (agree_symm eq))
  exact zle_trans (lex_at h hi xy) (lex_at k hi (agree_trans (agree_symm xy) eq))

theorem lex_congr {U V : PTm n} (hx : Γ ⊢[PRAAx] agree f X U d)
    (hy : Γ ⊢[PRAAx] agree f Y V d) (h : Γ ⊢[PRAAx] lex f X Y d) :
    Γ ⊢[PRAAx] lex f U V d :=
  lex_trans (lex_of_agree (agree_symm hx)) (lex_of_lex_of_agree h hy)

#print axioms agree_trans
#print axioms lex_of_lex_of_agree
#print axioms lex_trans
#print axioms lex_congr

end LeanProofs.IPRA.Foundations.SignedLex
