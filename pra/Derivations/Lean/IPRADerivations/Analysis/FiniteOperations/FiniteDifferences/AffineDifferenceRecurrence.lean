import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceStep
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceSupport

/-! # Forward differences of a variable number of affine factors

Induct on the factor count while keeping all the equations through
order d. If there are at most d factors, the extra difference at
order d+1 vanishes, so the last retained entry is constant. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem all_steps (A B : ZT 2) (d k i y : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ d)) ⟶
      ZT.eq (D A B (Syn.shift d) (Syn.shift k) (var 0) (succ (Syn.shift i)) (Syn.shift y))
        (D A B (Syn.shift d) (Syn.shift k) (var 0) (Syn.shift i) (Syn.shift y) +
          D A B (Syn.shift d) (Syn.shift k) (succ (var 0)) (Syn.shift i) (Syn.shift y))) := by
  ipra_binduct k using [subst_D]
  · ipra_enter [hj]
    exact initial_step _ _ _ _ _ _ (Common.le_of_lt_succ hj)
  · ipra_step [ih] using [subst_D]
    ipra_enter [hj] with [ih] using [subst_D,InductTactics.subst_up_shift_raw]
    ipra_cases (zero_or_succ (var 0)) as e with [ih,hj]
    · have low := lt_congr e (.eqRefl _) hj
      ipra_rw [e] using [subst_D]
      apply step_zero
      ipra_elim ih at zero with [low]
        using [subst_D,InductTactics.subst_inst_shift_raw,InductTactics.subst_up_shift_raw]
    · have low := lt_of_lt_of_le (Common.pred_lt e) (le_of_lt hj)
      have high := lt_congr e (.eqRefl _) hj
      ipra_rw [e] using [subst_D]
      apply step_succ _ _ _ _ _ _ _ (Common.le_of_lt_succ high)
      · ipra_elim ih at (succ (pred (var 0))) with [high]
          using [subst_D,InductTactics.subst_inst_shift_raw,InductTactics.subst_up_shift_raw]
      · ipra_elim ih at (pred (var 0)) with [low]
          using [subst_D,InductTactics.subst_inst_shift_raw,InductTactics.subst_up_shift_raw]

theorem step (A B : ZT 2) (d k j i y : PTm n) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] ZT.eq (D A B d k j (succ i) y)
      (D A B d k j i y + D A B d k (succ j) i y) := by
  have h := all_steps (Γ := Γ) A B d k i y
  ipra_elim h at j with [Common.lt_succ_of_le hj] using [subst_D]

theorem constant_top (A B : ZT 2) (d k i y : PTm n) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] ZT.eq (D A B d k d i y) (D A B d k d (succ i) y) := by
  have top := above A B d k (succ d) i y (le_refl _) (Common.lt_succ_of_le hk)
  ipra_zlc -step A B d k d i y (le_refl _) - top

#print axioms step
#print axioms constant_top

end LeanProofs.IPRA.Analysis.AffineDifference
