import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockCompletion

/-! # Reading the original and appended blocks of a completed matrix

The readback identities use only the recursion and the range of the chosen
row. They also apply independently of the proof of full row rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockMatrices (subst_vcatMat subst_subMat)
open RationalBlockSchur (blk subst_blk)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B r N s m k i j p : PTm n}

theorem takeRow_block (B m : PTm n) (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (takeRow B s N m i) zero j m) (blk B i j m) m m := by
  unfold blk
  ipra_rw [zero_mul m] using [subst_matEq,subst_subMat]
  exact matEq_trans (matEq_symm (column (takeRow B s N m i) m m hj))
    (RationalBlockProjection.project_block B m hi hj)

theorem appendAt_old (A B s m q : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (appendAt A B r s N m q) i j m) (blk A i j m) m m := by
  have h := stack_top A (takeRow B s N m q) one m hi hj
  ipra_rw [one_mul m] at h using [subst_matEq,subst_blk,subst_vcatMat]
  exact h

theorem appendAt_new {q : PTm n} (A B r m : PTm n)
    (hq : Γ ⊢[PRAAx] lt q s) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (appendAt A B r s N m q) r j m) (blk B q j m) m m := by
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have h := stack_bot A (takeRow B s N m q) r m hz hj
  ipra_rw [one_mul m,add_zero r] at h using [subst_matEq,subst_blk,subst_vcatMat]
  exact matEq_trans h (takeRow_block B m hq hj)

private theorem keep (A B s m t : PTm n)
    (lo : Γ ⊢[PRAAx] le r p) (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (completeRows A B r s N m (p+t)) i j m)
      (blk (completeRows A B r s N m p) i j m) m m := by
  ipra_binduct t using [subst_matEq,subst_blk,subst_completeRows]
  · ipra_rw [add_zero p] using [subst_matEq,subst_blk,subst_completeRows]
    exact matEq_refl _ _ _
  · ipra_step [ih] with [lo,hi,hj] using [subst_matEq,subst_blk,subst_completeRows]
    ipra_scope u _ Δ shifting [A,B,s,N,m,p]
    have h := le_add_right (Γ := Δ) p' u
    ipra_rw [add_succ,completeRows_succ A' B' s' N' m' (le_trans lo h)]
      using [subst_matEq,subst_blk]
    exact matEq_trans (appendAt_old _ _ _ _ _ (lt_of_lt_of_le hi h) hj) ih

theorem completeRows_keep (A B s m : PTm n)
    (lo : Γ ⊢[PRAAx] le r p) (pk : Γ ⊢[PRAAx] le p k)
    (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (completeRows A B r s N m k) i j m)
      (blk (completeRows A B r s N m p) i j m) m m := by
  ipra_rw [eq_add_of_le pk] using [subst_matEq,subst_blk,subst_completeRows]
  exact keep _ _ _ _ _ lo hi hj

theorem completeRows_prefix (A B s m : PTm n)
    (lo : Γ ⊢[PRAAx] le r k) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (completeRows A B r s N m k) i j m) (blk A i j m) m m := by
  have h := completeRows_keep A B s m (le_refl r) lo hi hj
  ipra_rw [completeRows_start] at h using [subst_matEq,subst_blk]
  exact h

theorem completeRows_chosen (lo : Γ ⊢[PRAAx] le r i) (hi : Γ ⊢[PRAAx] lt i k)
    (hj : Γ ⊢[PRAAx] lt j N) (ok : Γ ⊢[PRAAx] lt (choiceAt A B r s N m i) s) :
    Γ ⊢[PRAAx] matEq (blk (completeRows A B r s N m k) i j m)
      (blk B (choiceAt A B r s N m i) j m) m m := by
  refine matEq_trans (completeRows_keep A B s m (le_trans lo (le_succ_self i)) hi
    (le_refl (succ i)) hj) ?_
  ipra_rw [completeRows_succ A B s N m lo] using [subst_matEq,subst_blk]
  exact appendAt_new _ _ _ _ ok hj

#print axioms takeRow_block
#print axioms appendAt_old
#print axioms appendAt_new
#print axioms completeRows_keep
#print axioms completeRows_prefix
#print axioms completeRows_chosen

end LeanProofs.IPRA.Analysis.RationalBlockRank
