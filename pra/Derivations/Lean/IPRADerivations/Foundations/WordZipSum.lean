import IPRADerivations.Foundations.WordZipReindex
import IPRADerivations.Foundations.SignedIncidence
import IPRADerivations.Combinatorics.SignedReindex
import IPRADerivations.Core.BlockSum

/-! # Group a signed sum by the quotients of its digits

The inner sum varies every remainder independently while fixing the
word of quotients. Vanishing for each quotient word implies vanishing
of the original sum. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.Foundations.WordZip

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (signed_sum)
open FiniteSetExponential (pair_fst pair_snd)
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B N x y z : PTm n}

def mapped (f : PTm 2) : PTm 2 :=
  inst2 f (inst2 combine (var 0) (fstT (var 1))) (sndT (var 1))

def row (f : ZB) : ZB := ⟨offB (mapped f.pos),offB (mapped f.neg)⟩
def rows (f : ZB) : ZB := ⟨blkB (mapped f.pos),blkB (mapped f.neg)⟩

def rowData (A B N x z : PTm n) :=
  pairT (x * pw B N) (pairT (params A B N) z)

def rowsData (A B N z : PTm n) :=
  pairT (pw B N) (pairT (params A B N) z)

ipra_subst rowData [subst_params]
ipra_subst rowsData [subst_params]

theorem mapped_at (f : PTm 2) (k w z : PTm n) :
    Γ ⊢[PRAAx] inst2 (mapped f) k (pairT w z) ≐ inst2 f (inst2 combine k w) z := by
  unfold mapped
  generalize combine = g
  ipra_eval [subst_inst2]
  exact congrInst2 _ (congrInst2 _ (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

theorem mapped_pair (f : PTm 2) (A x z : PTm n) (hy : Γ ⊢[PRAAx] lt y (pw B N)) :
    Γ ⊢[PRAAx] inst2 (offB (mapped f)) y (rowData A B N x z) ≐
      inst2 f (join A B N x y) z := by
  have hp := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hy)
  refine (inst2_offB_pair _ _ _ _).eqTrans ((mapped_at _ _ _ _).eqTrans ?_)
  ipra_rw [combine_at,pair_fst hp hy,pair_snd hp hy] using [subst_inst2,subst_join]

theorem row_at (f : ZB) (A x z : PTm n) (hy : Γ ⊢[PRAAx] lt y (pw B N)) :
    ZT.toZ Γ ((row f).val y (rowData A B N x z)) = ZT.toZ Γ (f.val (join A B N x y) z) := by
  simp only [ZB.toZ_val,row]
  rw [natEq (mapped_pair f.pos A x z hy),natEq (mapped_pair f.neg A x z hy)]

theorem rows_at (f : ZB) (A B N x z : PTm n) :
    ZT.toZ Γ ((rows f).val x (rowsData A B N z)) =
      ZT.toZ Γ ((row f).sum (pw B N) (rowData A B N x z)) := by
  simp only [rows,rowsData,ZB.toZ_val,ZB.toZ_sum]
  rw [natEq (blk_at _ _ _ _),natEq (blk_at _ _ _ _)]
  rfl

theorem sum_rows (f : ZB) (N z : PTm n) (ha : Γ ⊢[PRAAx] le one A)
    (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (pw (A*B) N) z) ((rows f).sum (pw A N) (rowsData A B N z)) := by
  have h : Γ ⊢[PRAAx] ZT.eq
      ((ZB.mk (mapped f.pos) (mapped f.neg)).sum (pw A N * pw B N) (pairT (params A B N) z))
      (f.sum (pw A N * pw B N) z) := by
    refine signed_sum (embedding N ha hb) ?_
    ipra_enter [_hi] using [subst_params]
    apply ZT.derive
    simp only [ZB.toZ_val]
    rw [natEq (mapped_at _ _ _ _),natEq (mapped_at _ _ _ _)]
  apply ZT.derive
  refine Eq.trans ?_ ((ZT.toZ_eq h).symm.trans ?_)
  · simp only [ZB.toZ_sum]
    rw [natEq (congrAp2 _ (pw_mul_bases _ _ _) (.eqRefl _)),
      natEq (congrAp2 _ (pw_mul_bases _ _ _) (.eqRefl _))]
  simp only [ZB.toZ_sum,rows,rowsData]
  rw [natEq (block_sum _ _ _ _),natEq (block_sum _ _ _ _)]

theorem zero_of_rows (f : ZB) (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw A N)) ⟶
      ZT.eq ((row f).sum (Syn.shift (pw B N))
        (rowData (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0) (Syn.shift z)))
        (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (pw (A*B) N) z) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_eq (sum_rows f N z ha hb)]
  refine (SignedIncidence.constant_sum (K := ZT.ofNat zero) ?_).trans (by simp)
  ipra_enter [hx] using [subst_rowsData]
  apply ZT.derive
  rw [rows_at]
  have e := h.allOpen
  simp only [Syn.shift,pw,subst_ap2] at e
  exact ZT.toZ_eq (e.wk.impE hx)

#print axioms row_at
#print axioms sum_rows
#print axioms zero_of_rows

end LeanProofs.IPRA.Foundations.WordZip
