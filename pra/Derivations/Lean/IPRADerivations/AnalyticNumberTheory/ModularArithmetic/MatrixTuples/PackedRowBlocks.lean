import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowWords

/-! # Consecutive blocks of rows of a residue matrix

There are r blocks of height d. The total height is written d*r
while the offset of block l is l*d. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt pair_eta fst_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d r k l i j A B : PTm n}

private def readBlock : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  row (fstT (fstT a)) (sndT (fstT a)) (sndT a) (fstT b) (sndT b + var 0)

def rowBlock (p d r k A l : PTm n) :=
  fromRows readBlock p d k (pairT (pairT (pairT p (d*r)) k) (pairT A (l*d)))

ipra_subst rowBlock [subst_fromRows]

theorem block_lt (hl : Γ ⊢[PRAAx] lt l r) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] lt (l*d+i) (d*r) :=
  lt_congr (.eqRefl _) (IPRA.mul_comm _ _) (pair_lt hl hi)

theorem block_index (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i (d*r)) :
    Γ ⊢[PRAAx] lt (quo i d) r :=
  fst_lt (Common.pos_of_one_le hd) (lt_congr (.eqRefl _) (IPRA.mul_comm _ _) hi)

theorem rowBlock_lt (d r k A l : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (rowBlock p d r k A l) (size p d k) :=
  fromRows_lt _ _ _ _ hp

theorem rowBlock_eq (p d r k l : PTm n) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] rowBlock p d r k A l ≐ rowBlock p d r k B l := by
  ipra_rw [h] using [subst_rowBlock]

theorem rowBlock_at (r k A l : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row p d k (rowBlock p d r k A l) i ≐ row p (d*r) k A (l*d+i) := by
  have e : Γ ⊢[PRAAx] inst2 readBlock i (pairT (pairT (pairT p (d*r)) k) (pairT A (l*d))) ≐
      row p (d*r) k A (l*d+i) := by
    ipra_eval [readBlock,subst_row]
  exact (fromRows_at _ hp hi (lt_congr e.eqSymm (.eqRefl _) (row_lt _ _ _ _ hp))).eqTrans e

theorem rowBlock_entry (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hl : Γ ⊢[PRAAx] lt l r) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry p d (rowBlock p d r k A l) i j ≐ entry p (d*r) A (l*d+i) j := by
  refine (row_at _ hp hi hj).eqSymm.eqTrans (Prf.eqTrans ?_ (row_at _ hp (block_lt hl hi) hj))
  ipra_rw [rowBlock_at _ _ _ _ hp hi] using [subst_entry]

def agreeBlocks (p d r k A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    rowBlock (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift k) (Syn.shift A) (var 0) ≐
    rowBlock (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift k) (Syn.shift B) (var 0))

ipra_subst agreeBlocks [Syn.shift_subst,Syn.subst_shift,subst_rowBlock]

theorem agreeBlocks_at (h : Γ ⊢[PRAAx] agreeBlocks p d r k A B) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] rowBlock p d r k A l ≐ rowBlock p d r k B l := by
  unfold agreeBlocks at h
  ipra_elim h at l with [hl] using [subst_rowBlock]

theorem ext_blocks (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] lt A (size p (d*r) k)) (hb : Γ ⊢[PRAAx] lt B (size p (d*r) k))
    (h : Γ ⊢[PRAAx] agreeBlocks p d r k A B) : Γ ⊢[PRAAx] A ≐ B := by
  refine ext_rows hp ha hb ?_
  unfold agreeRows
  ipra_enter [hi] with [hp,hd,h] using [subst_agreeBlocks,subst_row]
  have a := Common.pos_of_one_le hd
  have e := agreeBlocks_at h (block_index hd hi)
  ipra_rw [pair_eta a (var 0)] using [subst_row]
  have b := (div_mod_at (x := var 0) a).andE₂
  exact (rowBlock_at _ _ _ _ hp b).eqSymm.eqTrans ((row_eq _ _ _ _ e).eqTrans (rowBlock_at _ _ _ _ hp b))

#print axioms rowBlock_entry
#print axioms ext_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
