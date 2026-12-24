import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceProgram
import IPRADerivations.Core.RewriteTactics

/-! # One more factor preserves the forward difference equations

At order zero only the current equation is needed. At a positive
order the preceding equation supplies the other input. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open RowVariation (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem affine_step (a b : ZT n) (i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (a + ZT.ofNat (succ i) * b) (a + ZT.ofNat i * b + b) := by
  ipra_lc

theorem D_next (A B : ZT 2) (d k j i y : PTm n) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] ZT.eq (D A B d (succ k) (succ j) i y)
      (update (entry A k y + ZT.ofNat i * entry B k y) (entry B k y) (succ j)
        (D A B d k (succ j) i y) (D A B d k j i y)) := by
  have h := D_succ A B d k (succ j) i y (Common.succ_le_succ hj)
  ipra_rw [pred_succ j] at h using [subst_D,subst_update,RowVariation.subst_entry]
  exact h

theorem step_zero (A B : ZT 2) (d k i y : PTm n)
    (h : Γ ⊢[PRAAx] ZT.eq (D A B d k zero (succ i) y)
      (D A B d k zero i y + D A B d k (succ zero) i y)) :
    Γ ⊢[PRAAx] ZT.eq (D A B d (succ k) zero (succ i) y)
      (D A B d (succ k) zero i y + D A B d (succ k) (succ zero) i y) := by
  have advance := advance_zero (D A B d k (pred zero) i y) (D A B d k (pred zero) (succ i) y)
    (affine_step (entry A k y) (entry B k y) i) h
  ipra_zlc D_succ A B d k zero (succ i) y (zero_le _) + advance -
    D_succ A B d k zero i y (zero_le _) - D_next A B d k zero i y (zero_le _)

theorem step_succ (A B : ZT 2) (d k j i y : PTm n) (hj : Γ ⊢[PRAAx] le (succ j) d)
    (here : Γ ⊢[PRAAx] ZT.eq (D A B d k (succ j) (succ i) y)
      (D A B d k (succ j) i y + D A B d k (succ (succ j)) i y))
    (prev : Γ ⊢[PRAAx] ZT.eq (D A B d k j (succ i) y)
      (D A B d k j i y + D A B d k (succ j) i y)) :
    Γ ⊢[PRAAx] ZT.eq (D A B d (succ k) (succ j) (succ i) y)
      (D A B d (succ k) (succ j) i y + D A B d (succ k) (succ (succ j)) i y) := by
  have advance := advance_succ j (affine_step (entry A k y) (entry B k y) i) here prev
  have bound := le_trans (le_succ_self j) hj
  ipra_zlc D_next A B d k j (succ i) y bound + advance -
    D_next A B d k j i y bound - D_next A B d k (succ j) i y hj

#print axioms affine_step
#print axioms D_next
#print axioms step_zero
#print axioms step_succ

end LeanProofs.IPRA.Analysis.AffineDifference
