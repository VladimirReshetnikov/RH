import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.EvalTactics

/-! # Natural sums over consecutive equal-width blocks -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.BlockedSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each index selects one consecutive block, with the width and
the original parameter paired together. -/
def blockBody (f : PTm 2) : PTm 2 :=
  let W := fstT (var 1)
  ap2 (sumF (offB f)) W (pairT (W * var 0) (sndT (var 1)))

theorem block_body_at (f : PTm 2) (W x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (blockBody f) i (pairT W x) ≐
      ap2 (sumF (offB f)) W (pairT (W*i) x) := by
  ipra_eval [blockBody,subst_ap2]

theorem offset_block_at (f : PTm 2) (W x i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (blockBody f)) j (pairT i (pairT W x)) ≐
      ap2 (sumF (offB f)) W (pairT (W*(i+j)) x) :=
  (inst2_offB_pair _ _ _ _).eqTrans (block_body_at _ _ _ _)

/-- Split a flat interval into M consecutive blocks of width W.
Both empty blocks and the empty family are allowed. -/
theorem flat_sum_eq_blocks (f : PTm 2) (W M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF f) (W*M) x ≐ ap2 (sumF (blockBody f)) M (pairT W x) := by
  ipra_induct M using [subst_ap2]
  · ipra_rw [mul_zero,sum_zero,sum_zero] using [subst_ap2]
  · ipra_step [ih] using [subst_ap2]
    ipra_rw [mul_succ,sum_split,ih,sum_succ',block_body_at] using [subst_ap2]

private def zeroTail (f : PTm 2) (x M N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift M) (var 0) ⟶ inst2 f (var 0) (Syn.shift x) ≐ zero)
ipra_subst zeroTail [Syn.subst_shift,Syn.shift_subst,subst_inst2]

private theorem tail_at (f : PTm 2) (x M N i : PTm n)
    (h : Γ ⊢[PRAAx] zeroTail f x M N) (hi : Γ ⊢[PRAAx] lt i N)
    (hm : Γ ⊢[PRAAx] le M i) : Γ ⊢[PRAAx] inst2 f i x ≐ zero := by
  unfold zeroTail at h
  ipra_elim h at i with [hi,hm] using [subst_inst2]

/-- Cut a sum at a bound stated in the original coordinates. -/
theorem sum_trim (f : PTm 2) (x M N : PTm n) (h : Γ ⊢[PRAAx] le M N)
    (tail : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift M) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF f) M x := by
  refine SumTactics.sum_cut_at_bounded _ h ?_
  change Γ ⊢[PRAAx] zeroTail f x M N at tail
  ipra_enter [hi] with [h,tail] using [subst_zeroTail]
  have bound := le_congr (add_succ (Syn.shift M) (var 0)) (eq_add_of_le h).eqSymm
    (add_le_add_left (Syn.shift M) hi)
  exact tail_at _ _ _ _ _ tail bound (le_add_right _ _)

#print axioms block_body_at
#print axioms offset_block_at
#print axioms flat_sum_eq_blocks
#print axioms sum_trim

end LeanProofs.IPRA.Foundations.BlockedSum
