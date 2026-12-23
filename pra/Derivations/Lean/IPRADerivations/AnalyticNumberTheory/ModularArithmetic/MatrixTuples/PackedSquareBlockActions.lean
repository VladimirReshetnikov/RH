import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesBlocks

/-! # Equality and actions on rectangular arrays of square blocks

Reading a block commutes with the left or right action of a direct
sum. Transposition swaps the two block indices and transposes the
individual block. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d r s i j X Y B C : PTm n}

def agreeSquareRow (p d r s X Y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    squareBlock (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift s) (Syn.shift X) (Syn.shift i) (var 0) ≐
    squareBlock (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift s) (Syn.shift Y) (Syn.shift i) (var 0))

def agreeSquareBlocks (p d r s X Y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    agreeSquareRow (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift s)
      (Syn.shift X) (Syn.shift Y) (var 0))

ipra_subst agreeSquareRow [Syn.shift_subst,Syn.subst_shift,subst_squareBlock]
ipra_subst agreeSquareBlocks [Syn.shift_subst,Syn.subst_shift,subst_agreeSquareRow]

theorem agreeSquareBlocks_at (h : Γ ⊢[PRAAx] agreeSquareBlocks p d r s X Y)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p d r s X i j ≐ squareBlock p d r s Y i j := by
  have a : Γ ⊢[PRAAx] agreeSquareRow p d r s X Y i := by
    unfold agreeSquareBlocks at h
    ipra_elim h at i with [hi] using [subst_agreeSquareRow]
  unfold agreeSquareRow at a
  ipra_elim a at j with [hj] using [subst_squareBlock]

theorem ext_squareBlocks (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] lt X (size p (d*r) (d*s))) (hy : Γ ⊢[PRAAx] lt Y (size p (d*r) (d*s)))
    (h : Γ ⊢[PRAAx] agreeSquareBlocks p d r s X Y) :
    Γ ⊢[PRAAx] X ≐ Y := by
  refine ext_blocks hp hd hx hy ?_
  unfold agreeBlocks
  ipra_enter [hi] with [hp,hd,h] using [subst_rowBlock,subst_agreeSquareBlocks]
  refine eq_of_transpose hp (rowBlock_lt _ _ _ _ _ hp) (rowBlock_lt _ _ _ _ _ hp) ?_
  refine ext_blocks hp hd (transpose_lt _ _ _ hp) (transpose_lt _ _ _ hp) ?_
  unfold agreeBlocks
  ipra_enter [hj] with [hp,h,hi] using [subst_transpose,subst_rowBlock,subst_agreeSquareBlocks]
  exact eq_of_transpose hp (rowBlock_lt _ _ _ _ _ hp) (rowBlock_lt _ _ _ _ _ hp)
    (agreeSquareBlocks_at h hi hj)

theorem squareBlock_transpose (d Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p d s r (transpose p (d*r) (d*s) Y) j i ≐
      transpose p d d (squareBlock p d r s Y i j) := by
  refine ext hp (squareBlock_lt _ _ _ _ _ _ hp) (transpose_lt _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hv,hu] with [hp,hi,hj] using [subst_squareBlock,subst_transpose,subst_entry]
  exact (squareBlock_entry _ hp hj hi hu hv).eqTrans
    ((transpose_at _ hp (block_lt hj hu) (block_lt hi hv)).eqTrans
      ((squareBlock_entry _ hp hi hj hv hu).eqSymm.eqTrans (transpose_at _ hp hu hv).eqSymm))

theorem squareBlock_copies_mul (Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] lt B (size p d d))
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p d r s (mul p (d*r) (d*r) (d*s) (copies p d r B) Y) i j ≐
      mul p d d d B (squareBlock p d r s Y i j) := by
  have a := (transpose_eq _ _ _ (rowBlock_copies_mul (d*s) B Y hp hd hi)).eqTrans
    (transpose_mul _ _ _ _ _ hp)
  have b := (rowBlock_eq p d s d j a).eqTrans (rowBlock_mul_right _ _ _ _ _ hp hj)
  exact (transpose_eq _ _ _ b).eqTrans
    ((transpose_mul _ _ _ _ _ hp).eqTrans (mul_eq _ _ _ _ (transpose_transpose hp hb) (.eqRefl _)))

theorem squareBlock_mul_copies (Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] lt C (size p d d))
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p d r s (mul p (d*r) (d*s) (d*s) Y (copies p d s C)) i j ≐
      mul p d d d (squareBlock p d r s Y i j) C := by
  have a := (transpose_eq _ _ _ (rowBlock_mul_right d (d*s) (d*s) Y (copies p d s C) hp hi)).eqTrans
    (transpose_mul _ _ _ _ _ hp)
  have b := a.eqTrans (mul_eq _ _ _ _ (transpose_copies s C hp hd) (.eqRefl _))
  have e := (rowBlock_eq p d s d j b).eqTrans (rowBlock_copies_mul _ _ _ hp hd hj)
  exact (transpose_eq _ _ _ e).eqTrans
    ((transpose_mul _ _ _ _ _ hp).eqTrans (mul_eq _ _ _ _ (.eqRefl _) (transpose_transpose hp hc)))

private theorem copies_row (B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] rowBlock p d r (d*r) (copies p d r B) i ≐
      mul p d d (d*r) B (rowBlock p d r (d*r) (unit p (d*r)) i) := by
  have u := le_trans Common.one_le_two hp
  exact (rowBlock_eq _ _ _ _ _ (mul_unit hp (copies_lt _ _ _ u)).eqSymm).eqTrans
    (rowBlock_copies_mul _ _ _ u hd hi)

theorem copies_mul (r B C : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] mul p (d*r) (d*r) (d*r) (copies p d r B) (copies p d r C) ≐
      copies p d r (mul p d d d B C) := by
  have u := le_trans Common.one_le_two hp
  refine ext_blocks u hd (mul_lt _ _ _ _ _ u) (copies_lt _ _ _ u) ?_
  unfold agreeBlocks
  ipra_enter [hi] with [hp,hd,u] using [subst_rowBlock,subst_copies,subst_mul]
  exact (rowBlock_copies_mul _ _ _ u hd hi).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (copies_row _ hp hd hi)).eqTrans
      ((mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans (copies_row _ hp hd hi).eqSymm))

#print axioms ext_squareBlocks
#print axioms squareBlock_transpose
#print axioms squareBlock_copies_mul
#print axioms squareBlock_mul_copies
#print axioms copies_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
