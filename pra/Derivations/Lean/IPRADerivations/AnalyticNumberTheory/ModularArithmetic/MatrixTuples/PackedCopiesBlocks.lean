import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesProduct

/-! # Intertwining two direct sums by square blocks

A rectangle with r block rows and s block columns intertwines copies
of B and C when each square block Z satisfies B Z = Z C. Transposing
each row block lets the same row extraction laws handle both axes. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d r s i j u v Y B C : PTm n}

private theorem transpose_copies_entry (B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i (d*r)) (hj : Γ ⊢[PRAAx] lt j (d*r)) :
    Γ ⊢[PRAAx] entry p (d*r) (transpose p (d*r) (d*r) (copies p d r B)) i j ≐
      entry p (d*r) (copies p d r (transpose p d d B)) i j := by
  have a := Common.pos_of_one_le hd
  have l := block_index hd hi
  have m := block_index hd hj
  have x := (div_mod_at (x := i) a).andE₂
  have y := (div_mod_at (x := j) a).andE₂
  refine (transpose_at _ hp hi hj).eqTrans ?_
  ipra_rw [pair_eta a i,pair_eta a j] using [subst_entry]
  exact (copies_entry _ hp hd m l y x).eqTrans
    ((congrAp2 remF (congrMul (eqb_comm _ _) (transpose_at _ hp x y).eqSymm) (.eqRefl p)).eqTrans
      (copies_entry _ hp hd l m x y).eqSymm)

theorem transpose_copies (r B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] transpose p (d*r) (d*r) (copies p d r B) ≐ copies p d r (transpose p d d B) := by
  refine ext hp (transpose_lt _ _ _ hp) (copies_lt _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hd] using [subst_entry,subst_transpose,subst_copies]
  exact transpose_copies_entry _ hp hd hi hj

/-- Block (i,j) of a rectangle with r by s blocks of side d. -/
def squareBlock (p d r s Y i j : PTm n) :=
  transpose p d d (rowBlock p d s d (transpose p d (d*s) (rowBlock p d r (d*s) Y i)) j)

ipra_subst squareBlock [subst_transpose,subst_rowBlock]

theorem squareBlock_lt (d r s Y i j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (squareBlock p d r s Y i j) (size p d d) :=
  transpose_lt _ _ _ hp

theorem squareBlock_entry (Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hu : Γ ⊢[PRAAx] lt u d) (hv : Γ ⊢[PRAAx] lt v d) :
    Γ ⊢[PRAAx] entry p d (squareBlock p d r s Y i j) u v ≐
      entry p (d*r) Y (i*d+u) (j*d+v) :=
  (transpose_at _ hp hu hv).eqTrans ((rowBlock_entry _ hp hj hv hu).eqTrans
    ((transpose_at _ hp (block_lt hj hv) hu).eqTrans (rowBlock_entry _ hp hi hu (block_lt hj hv))))

def blocksIntertwineAt (p d r s Y B C i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let Z := squareBlock (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift s)
      (Syn.shift Y) (Syn.shift i) (var 0)
    mul (Syn.shift p) (Syn.shift d) (Syn.shift d) (Syn.shift d) (Syn.shift B) Z ≐
      mul (Syn.shift p) (Syn.shift d) (Syn.shift d) (Syn.shift d) Z (Syn.shift C))

def blocksIntertwine (p d r s Y B C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    blocksIntertwineAt (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift s)
      (Syn.shift Y) (Syn.shift B) (Syn.shift C) (var 0))

ipra_subst blocksIntertwineAt [Syn.shift_subst,Syn.subst_shift,subst_squareBlock,subst_mul]
ipra_subst blocksIntertwine [Syn.shift_subst,Syn.subst_shift,subst_blocksIntertwineAt]

theorem blocksIntertwine_at (h : Γ ⊢[PRAAx] blocksIntertwine p d r s Y B C)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] mul p d d d B (squareBlock p d r s Y i j) ≐
      mul p d d d (squareBlock p d r s Y i j) C := by
  have a : Γ ⊢[PRAAx] blocksIntertwineAt p d r s Y B C i := by
    unfold blocksIntertwine at h
    ipra_elim h at i with [hi] using [subst_blocksIntertwineAt]
  unfold blocksIntertwineAt at a
  ipra_elim a at j with [hj] using [subst_mul,subst_squareBlock]

theorem eq_of_transpose {m k A D : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p m k)) (hb : Γ ⊢[PRAAx] lt D (size p m k))
    (e : Γ ⊢[PRAAx] transpose p m k A ≐ transpose p m k D) :
    Γ ⊢[PRAAx] A ≐ D :=
  (transpose_transpose hp ha).eqSymm.eqTrans
    ((transpose_eq p k m e).eqTrans (transpose_transpose hp hb))

private theorem transpose_action {Z : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (hz : Γ ⊢[PRAAx] lt Z (size p d d))
    (h : Γ ⊢[PRAAx] mul p d d d B (transpose p d d Z) ≐ mul p d d d (transpose p d d Z) C) :
    Γ ⊢[PRAAx] mul p d d d Z (transpose p d d B) ≐ mul p d d d (transpose p d d C) Z := by
  have e := transpose_transpose hp hz
  exact (mul_eq _ _ _ _ e.eqSymm (.eqRefl _)).eqTrans ((transpose_mul _ _ _ _ _ hp).eqSymm.eqTrans
    ((transpose_eq _ _ _ h).eqTrans ((transpose_mul _ _ _ _ _ hp).eqTrans
      (mul_eq _ _ _ _ (.eqRefl _) e))))

theorem rowBlock_intertwines (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] blocksIntertwine p d r s Y B C) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] mul p d d (d*s) B (rowBlock p d r (d*s) Y i) ≐
      mul p d (d*s) (d*s) (rowBlock p d r (d*s) Y i) (copies p d s C) := by
  refine eq_of_transpose hp (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  refine (transpose_mul _ _ _ _ _ hp).eqTrans (Prf.eqTrans ?_ (transpose_mul _ _ _ _ _ hp).eqSymm)
  refine Prf.eqTrans ?_ (mul_eq _ _ _ _ (transpose_copies _ _ hp hd).eqSymm (.eqRefl _))
  refine ext_blocks hp hd (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agreeBlocks
  ipra_enter [hj] with [hp,hd,h,hi] using
    [subst_mul,subst_rowBlock,subst_transpose,subst_copies,subst_blocksIntertwine]
  have a := blocksIntertwine_at h hi hj
  unfold squareBlock at a
  exact (rowBlock_mul_right _ _ _ _ _ hp hj).eqTrans
    ((transpose_action hp (rowBlock_lt _ _ _ _ _ hp) a).eqTrans
      (rowBlock_copies_mul _ _ _ hp hd hj).eqSymm)

theorem copies_intertwine (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] blocksIntertwine p d r s Y B C) :
    Γ ⊢[PRAAx] mul p (d*r) (d*r) (d*s) (copies p d r B) Y ≐
      mul p (d*r) (d*s) (d*s) Y (copies p d s C) := by
  refine ext_blocks hp hd (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agreeBlocks
  ipra_enter [hi] with [hp,hd,h] using [subst_mul,subst_copies,subst_rowBlock,subst_blocksIntertwine]
  exact (rowBlock_copies_mul _ _ _ hp hd hi).eqTrans
    ((rowBlock_intertwines hp hd h hi).eqTrans (rowBlock_mul_right _ _ _ _ _ hp hi).eqSymm)

#print axioms transpose_copies
#print axioms squareBlock_lt
#print axioms squareBlock_entry
#print axioms blocksIntertwine_at
#print axioms eq_of_transpose
#print axioms rowBlock_intertwines
#print axioms copies_intertwine

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
