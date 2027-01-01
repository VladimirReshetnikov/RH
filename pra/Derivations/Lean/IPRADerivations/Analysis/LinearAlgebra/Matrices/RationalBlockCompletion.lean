import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockExtension

/-! # Extending independent rows over a field by a primitive recursion

Start with the prescribed rows and apply the kernel selection once per
additional row. The choice at an absolute row index depends only on the
preceding rows, so it is available without storing or decoding a list. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField isBlockAlgMat subst_isBlockAlgMat)
open RationalFullRankSolver (fullColumns subst_fullColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B r N s m k i t : PTm n}

private def growStep : PTm 3 :=
  let p := sndT (var 2)
  let q := sndT p
  let B := fstT p
  let i := fstT (fstT q) + var 0
  let s := sndT (fstT q)
  let N := fstT (sndT q)
  let m := sndT (sndT q)
  appendAt (var 1) B i s N m (nextRow (var 1) B i s N m)

private def grow (A B r s N m t : PTm n) :=
  ap2 (rec2 (fstT (var 0)) growStep) t (pairT A (pairT B (pairT (pairT r s) (pairT N m))))

/-- Complete the initial `r` rows of `A` to `k` rows using the `s` rows of `B`. -/
def completeRows (A B r s N m k : PTm n) := grow A B r s N m (monus k r)

/-- Index in `B` chosen for absolute row `i` of any completion past `i`, where `r ≤ i`. -/
def choiceAt (A B r s N m i : PTm n) := nextRow (completeRows A B r s N m i) B i s N m

ipra_subst grow [subst_ap2,subst_pairT]
ipra_subst completeRows [subst_grow]
ipra_subst choiceAt [subst_nextRow,subst_completeRows]

private theorem grow_zero (A B r s N m : PTm n) :
    Γ ⊢[PRAAx] grow A B r s N m zero ≐ A := by
  unfold grow
  refine (rec2_zero (fstT (var 0)) growStep _).eqTrans ?_
  ipra_eval

private theorem grow_succ (A B r s N m t : PTm n) :
    let X := grow A B r s N m t
    Γ ⊢[PRAAx] grow A B r s N m (succ t) ≐
      appendAt X B (r+t) s N m (nextRow X B (r+t) s N m) := by
  intro X
  unfold grow
  refine (rec2_succ (fstT (var 0)) growStep t _).eqTrans ?_
  ipra_eval [growStep,X,grow,subst_appendAt,subst_nextRow]

theorem completeRows_start (A B r s N m : PTm n) :
    Γ ⊢[PRAAx] completeRows A B r s N m r ≐ A := by
  unfold completeRows
  ipra_rw [monus_self r] using [subst_grow]
  exact grow_zero _ _ _ _ _ _

theorem completeRows_succ (A B s N m : PTm n) (lo : Γ ⊢[PRAAx] le r i) :
    Γ ⊢[PRAAx] completeRows A B r s N m (succ i) ≐
      appendAt (completeRows A B r s N m i) B i s N m (choiceAt A B r s N m i) := by
  unfold choiceAt completeRows
  ipra_rw [Common.monus_succ_of_le lo,grow_succ,← eq_add_of_le lo] using
    [subst_grow,subst_appendAt,subst_nextRow]

private theorem grow_full (hm : Γ ⊢[PRAAx] le one m)
    (field : Γ ⊢[PRAAx] isRatField E a m)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a r N m A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a s N m B)
    (full : Γ ⊢[PRAAx] fullColumns (transpose A (r*m) (N*m)) (N*m) (r*m))
    (room : Γ ⊢[PRAAx] le (r+t) (count B s N m)) :
    let X := grow A B r s N m t
    Γ ⊢[PRAAx] isBlockAlgMat E a (r+t) N m X ⋏
      fullColumns (transpose X ((r+t)*m) (N*m)) (N*m) ((r+t)*m) := by
  dsimp only
  ipra_binduct_upto t using [subst_grow,subst_isBlockAlgMat,subst_fullColumns,subst_transpose]
  · ipra_rw [grow_zero,add_zero] using [subst_isBlockAlgMat,subst_fullColumns,subst_transpose]
    exact .andI ha full
  · ipra_step [ih,hi] with [hm,field,hb,room] using [subst_grow,subst_isBlockAlgMat,
      subst_fullColumns,subst_transpose,subst_count,subst_isRatField]
    ipra_scope j _ _ shifting [r]
    ipra_rw [grow_succ,add_succ] using [subst_isBlockAlgMat,subst_fullColumns,subst_transpose]
    exact (extend_one hm field ih.andE₁ hb ih.andE₂
      (lt_of_lt_of_le (Order.add_lt_add_left r' hi) room)).andE₂

theorem complete_rows (hm : Γ ⊢[PRAAx] le one m)
    (field : Γ ⊢[PRAAx] isRatField E a m)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a r N m A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a s N m B)
    (full : Γ ⊢[PRAAx] fullColumns (transpose A (r*m) (N*m)) (N*m) (r*m))
    (lo : Γ ⊢[PRAAx] le r k) (room : Γ ⊢[PRAAx] le k (count B s N m)) :
    let X := completeRows A B r s N m k
    Γ ⊢[PRAAx] isBlockAlgMat E a k N m X ⋏
      fullColumns (transpose X (k*m) (N*m)) (N*m) (k*m) := by
  have h := grow_full hm field ha hb full (le_congr (eq_add_of_le lo) (.eqRefl _) room)
  ipra_rw [← eq_add_of_le lo] at h using [subst_isBlockAlgMat,subst_fullColumns,subst_transpose]
  exact h

theorem choiceAt_lt (hm : Γ ⊢[PRAAx] le one m)
    (field : Γ ⊢[PRAAx] isRatField E a m)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a r N m A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a s N m B)
    (full : Γ ⊢[PRAAx] fullColumns (transpose A (r*m) (N*m)) (N*m) (r*m))
    (lo : Γ ⊢[PRAAx] le r i) (room : Γ ⊢[PRAAx] lt i (count B s N m)) :
    Γ ⊢[PRAAx] lt (choiceAt A B r s N m i) s :=
  (next_row hm field (complete_rows hm field ha hb full lo (le_of_lt room)).andE₁ hb room).andE₁

#print axioms completeRows_start
#print axioms completeRows_succ
#print axioms complete_rows
#print axioms choiceAt_lt

end LeanProofs.IPRA.Analysis.RationalBlockRank
