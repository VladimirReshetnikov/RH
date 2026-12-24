import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceInitial
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Differences above the number of factors vanish -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem support_step (A B : ZT 2) (d k j i y : PTm n)
    (hj : Γ ⊢[PRAAx] le j (succ d))
    (here : Γ ⊢[PRAAx] ZT.eq (D A B d k j i y) (ZT.ofNat zero))
    (prev : Γ ⊢[PRAAx] ZT.eq (D A B d k (pred j) i y) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq (D A B d (succ k) j i y) (ZT.ofNat zero) := by
  have e := D_succ A B d k j i y hj
  have h := support (RowVariation.entry A k y + ZT.ofNat i * RowVariation.entry B k y)
    (RowVariation.entry B k y) j here prev
  ipra_zlc e + h

private theorem all_high (A B : ZT 2) (d k i y : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ (succ d))) ⟶ lt (Syn.shift k) (var 0) ⟶
      ZT.eq (D A B (Syn.shift d) (Syn.shift k) (var 0) (Syn.shift i) (Syn.shift y))
        (ZT.ofNat zero)) := by
  ipra_binduct k using [subst_D]
  · ipra_enter [hj,hk]
    have e := Common.pos_of_one_le hk
    have bound := Common.le_of_lt_succ (lt_of_lt_of_le (Common.pred_lt e)
      (Common.le_of_lt_succ hj))
    ipra_rw [e] using [subst_D]
    exact initial_high _ _ _ _ _ _ bound
  · ipra_step [ih] using [subst_D]
    ipra_enter [hj,hk] with [ih] using [subst_D,InductTactics.subst_up_shift_raw]
    have e := Common.pos_of_one_le (le_trans (Common.one_le_succ _) (le_of_lt hk))
    have low : _ ⊢[PRAAx] lt (var 1) (pred (var 0)) := Order.le_of_lt_succ (lt_congr (.eqRefl _) e hk)
    have bound := lt_of_lt_of_le (Common.pred_lt e) (le_of_lt hj)
    apply support_step _ _ _ _ _ _ _ (Common.le_of_lt_succ hj)
    · ipra_elim ih at (var 0) with [hj,lt_of_le_of_lt (le_succ_self _) hk]
        using [subst_D,InductTactics.subst_inst_shift_raw,InductTactics.subst_up_shift_raw]
    · ipra_elim ih at (pred (var 0)) with [bound,low]
        using [subst_D,InductTactics.subst_inst_shift_raw,InductTactics.subst_up_shift_raw]

theorem above (A B : ZT 2) (d k j i y : PTm n)
    (hj : Γ ⊢[PRAAx] le j (succ d)) (hk : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] ZT.eq (D A B d k j i y) (ZT.ofNat zero) := by
  have h := all_high (Γ := Γ) A B d k i y
  ipra_elim h at j with [Common.lt_succ_of_le hj,hk] using [subst_D]

#print axioms above

end LeanProofs.IPRA.Analysis.AffineDifference
