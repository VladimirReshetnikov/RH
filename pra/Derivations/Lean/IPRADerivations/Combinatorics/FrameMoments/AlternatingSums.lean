import IPRADerivations.Combinatorics.FrameMoments.AlternatingTerms

/-! # Recurrences for the alternating sum and first moment -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames (reduced)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r b j : PTm n}

def partialSum (w : Bool) (q r b j : PTm n) := (body w).sum j (args q r b)
def moment (w : Bool) (q r b : PTm n) := partialSum w q r b (succ r)

ipra_subst partialSum [ZB.subst_sum,subst_args]
ipra_subst moment [subst_partialSum]

theorem sum_empty (w : Bool) (q r b : PTm n) :
    ZT.toZ Γ (partialSum w q r b zero) = 0 := ZB.toZ_sum_zero _ _

theorem sum_next (w : Bool) (q r b j : PTm n) :
    ZT.toZ Γ (partialSum w q r b (succ j)) =
      ZT.toZ Γ (partialSum w q r b j) + ZT.toZ Γ (entry w q r b j) := by
  unfold partialSum
  rw [ZB.toZ_sum_succ,ZT.toZ_eq (body_at _ _ _ _ _)]

theorem sum_first (w : Bool) (q r b : PTm n) :
    ZT.toZ Γ (partialSum w q r b one) = if w then 0 else Groth.ι (Q.mk Γ (reduced q r)) := by
  rw [show (one : PTm n) = succ zero by rfl,sum_next,sum_empty,entry_zero,_root_.zero_add]

theorem at_height_zero (w : Bool) (q r j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (partialSum w q r zero (succ j)) (partialSum w q r zero one) := by
  ipra_induct j using [ZT.subst_eq,subst_partialSum]
  · exact ZT.derive rfl
  ipra_step [ih] using [ZT.subst_eq,subst_partialSum]
  apply ZT.derive
  rw [sum_next,entry_vanish _ _ _ (Common.one_le_succ _),ZT.toZ_eq ih,_root_.add_zero]

theorem moment_zero (w : Bool) (q r : PTm n) :
    ZT.toZ Γ (moment w q r zero) = if w then 0 else Groth.ι (Q.mk Γ (reduced q r)) :=
  (ZT.toZ_eq (at_height_zero w q r r)).trans (sum_first w _ _ _)

private theorem extend_step (w : Bool) (b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] lt j r)
    (ih : Γ ⊢[PRAAx] ZT.eq (partialSum w q r (succ b) (succ j))
      (update w q b (partialSum w q r b (succ j)) (partialSum w q r b j) (partialSum false q r b j))) :
    Γ ⊢[PRAAx] ZT.eq (partialSum w q r (succ b) (succ (succ j)))
      (update w q b (partialSum w q r b (succ (succ j)))
        (partialSum w q r b (succ j)) (partialSum false q r b (succ j))) := by
  apply ZT.derive
  rw [sum_next,ZT.toZ_eq ih,entry_step w b hq hj]
  cases w <;> simp only [update,Bool.false_eq_true,if_false,if_true,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_sub,
    sum_next,ZT.toZ_ofNat,Q.mk_zero,map_zero] <;> ring

theorem partial_step (w : Bool) (b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hj : Γ ⊢[PRAAx] le j r) :
    Γ ⊢[PRAAx] ZT.eq (partialSum w q r (succ b) (succ j))
      (update w q b (partialSum w q r b (succ j)) (partialSum w q r b j) (partialSum false q r b j)) := by
  ipra_induct_upto j using [ZT.subst_eq,subst_partialSum,subst_update]
  · apply ZT.derive
    cases w <;> simp [update,sum_next,sum_empty,entry_zero]
  ipra_step [ih,hi] with [hq,hj] using [ZT.subst_eq,subst_partialSum,subst_update]
  exact extend_step _ _ hq (lt_of_lt_of_le hi hj) ih

theorem cutoff (w : Bool) (q : PTm n) (hb : Γ ⊢[PRAAx] lt b r) :
    ZT.toZ Γ (partialSum w q r b r) = ZT.toZ Γ (moment w q r b) := by
  unfold moment
  rw [sum_next,entry_vanish _ _ _ hb,_root_.add_zero]

theorem moment_step (w : Bool) (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] lt b r) :
    ZT.toZ Γ (moment w q r (succ b)) =
      ZT.toZ Γ (update w q b (moment w q r b) (moment w q r b) (moment false q r b)) := by
  refine (ZT.toZ_eq (partial_step w b hq (le_refl r))).trans ?_
  cases w <;> simp only [update,Bool.false_eq_true,if_false,if_true,ZT.toZ_add,ZT.toZ_mul,
    ZT.toZ_sub,cutoff _ _ hb] <;> rfl

#print axioms moment_zero
#print axioms moment_step

end LeanProofs.IPRA.Combinatorics.FrameMoments
