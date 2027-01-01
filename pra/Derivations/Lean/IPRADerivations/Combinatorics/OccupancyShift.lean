import IPRADerivations.Combinatorics.OccupancyTranspose

/-! # Prepending full columns to a diagram

Pad the old profile by zero rows, then add B to every row length.
Transposition gives B full columns followed by the old columns.
These identities hold for all row profiles, even if unsorted. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.Occupancy

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_zero_of_le lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.BlockedSum (sum_trim)
open LeanProofs.IPRA.SumTactics (sum_const_of)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N L B c W x y : PTm n} {f g : PTm 2}

def prepend (f g : PTm 2) (N L B x y : PTm n) :=
  le N L ⋏
    Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ inst2 f (var 0) (Syn.shift x) + Syn.shift B) ⋏
    Fm.all (le (Syn.shift N) (var 0) ⟶ inst2 f (var 0) (Syn.shift x) ≐ zero)

ipra_subst prepend

theorem transpose_full (h : Γ ⊢[PRAAx] prepend f g N L B x y) (hc : Γ ⊢[PRAAx] lt c B) :
    Γ ⊢[PRAAx] inst2 (transpose g) c (pairT L y) ≐ L := by
  refine (oB_at _ _ _ _).eqTrans ((sum_const_of _ _ one _ ?_).eqTrans (Common.mul_one_right _))
  ipra_enter [hi] with [hc]
  have q := h.andE₂.andE₁.allOpen.wk.impE hi
  exact (Fubini.row_pt _ _ _ _).eqTrans ((initial_lt_bit _ _ _ _).eqTrans
    ((lt_bit_one_iff _ _).iffMpr (lt_congr (.eqRefl _) q.eqSymm (lt_of_lt_of_le hc (le_add_left _ _)))))

theorem transpose_shift (c : PTm n) (h : Γ ⊢[PRAAx] prepend f g N L B x y) :
    Γ ⊢[PRAAx] inst2 (transpose g) (c+B) (pairT L y) ≐ inst2 (transpose f) c (pairT N x) := by
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ ((sum_trim _ _ _ _ h.andE₁ ?_).eqTrans
    (oB_at _ _ _ _).eqSymm))
  · apply sum_congr_bounded
    ipra_enter [hi]
    have q := h.andE₂.andE₁.allOpen.wk.impE hi
    refine (Fubini.row_pt _ _ _ _).eqTrans ((initial_at _ _ _ _).eqTrans (Prf.eqTrans ?_
      ((Fubini.row_pt _ _ _ _).eqTrans (initial_at _ _ _ _)).eqSymm))
    exact Common.congrSg ((congrMonus q (.eqRefl _)).eqTrans (monus_add_add _ _ _))
  · ipra_enter [_hi,low]
    have q := h.andE₂.andE₂.allOpen.wk.wk.impE low
    exact (Fubini.row_pt _ _ _ _).eqTrans ((initial_lt_bit _ _ _ _).eqTrans
      (lt_bit_zero_of_le (Common.le_of_eq_zero q)))

theorem transpose_zero (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 f (var 0) (Syn.shift x)) (Syn.shift c))) :
    Γ ⊢[PRAAx] inst2 (transpose f) c (pairT N x) ≐ zero := by
  refine (oB_at _ _ _ _).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hi]
  exact (Fubini.row_pt _ _ _ _).eqTrans ((initial_lt_bit _ _ _ _).eqTrans
    (lt_bit_zero_of_le (h.allOpen.wk.impE hi)))

theorem transpose_lt (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 f (var 0) (Syn.shift x)) (Syn.shift W)))
    (pos : Γ ⊢[PRAAx] lt zero (inst2 (transpose f) c (pairT N x))) :
    Γ ⊢[PRAAx] lt c W := by
  refine .orE (lt_or_le c W) Prf.hyp0 ?_
  refine lt_zero_absurd _ (lt_congr (.eqRefl _) (transpose_zero ?_) pos.wk)
  have above := (show le W c :: Γ ⊢[PRAAx] le W c from .hyp0)
  ipra_enter [hi] with [above]
  exact le_trans (h.allOpen.wk.wk.impE hi) above

#print axioms subst_prepend
#print axioms transpose_full
#print axioms transpose_shift
#print axioms transpose_zero
#print axioms transpose_lt

end LeanProofs.IPRA.Combinatorics.Occupancy
