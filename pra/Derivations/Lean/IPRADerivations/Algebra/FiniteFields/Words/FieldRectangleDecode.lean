import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangleRecovery
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSquareBlockActions

/-! # Decoding a map between sums of dual companion blocks

Read one column from each square block. This recovers every bounded
field word. Conversely the expansion of the resulting word is the
given prime-coordinate rectangle whenever it is bounded and intertwines
the two dual actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d B Y r s i j : PTm n}

theorem dual_block_commutes (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] lt B (size p d d))
    (e : Γ ⊢[PRAAx] mul p (d*r) (d*r) (d*s) (transpose p (d*r) (d*r) (copies p d r B)) Y ≐
      mul p (d*r) (d*s) (d*s) Y (transpose p (d*s) (d*s) (copies p d s B)))
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] commutes p d B (transpose p d d (squareBlock p d r s Y i j)) := by
  let C := transpose p d d B
  let Z := squareBlock p d r s Y i j
  have a := (mul_eq p (d*r) (d*r) (d*s) (transpose_copies r B hp hd).eqSymm (.eqRefl Y)).eqTrans
    (e.eqTrans (mul_eq p (d*r) (d*s) (d*s) (.eqRefl Y) (transpose_copies s B hp hd)))
  have small := transpose_lt d d B hp
  have u : Γ ⊢[PRAAx] mul p d d d C Z ≐ mul p d d d Z C := by
    refine (squareBlock_copies_mul Y hp hd small hi hj).eqSymm.eqTrans
      (Prf.eqTrans ?_ (squareBlock_mul_copies Y hp hd small hi hj))
    ipra_rw [a] using [subst_squareBlock]
  have v := (transpose_mul d d d C Z hp).eqSymm.eqTrans
    ((transpose_eq _ _ _ u).eqTrans (transpose_mul d d d Z C hp))
  exact (mul_eq _ _ _ _ (.eqRefl _) (transpose_transpose hp hb).eqSymm).eqTrans
    (v.eqTrans (mul_eq _ _ _ _ (transpose_transpose hp hb) (.eqRefl _)))

#print axioms dual_block_commutes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H r s A Y i j : PTm n}

private def decodeCell : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let p := fstT a
  let f := sndT a
  let Z := squareBlock p f (fstT (fstT b)) (sndT (fstT b)) (sndT b) (var 1) (var 0)
  row p f f (transpose p f f Z) zero

def fieldDecode (p f r s Y : PTm n) :=
  pack decodeCell (pw p f) r s (pairT (pairT p f) (pairT (pairT r s) Y))

ipra_subst fieldDecode [subst_pack]

theorem fieldDecode_lt (f r s Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (fieldDecode p f r s Y) (size (pw p f) r s) :=
  pack_lt _ _ _ _ (pw_one_le hp f)

theorem fieldDecode_at (f Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] entry (pw p f) r (fieldDecode p f r s Y) i j ≐
      row p f f (transpose p f f (squareBlock p f r s Y i j)) zero := by
  have q := pw_one_le hp f
  refine (pack_at _ _ q hi hj).eqTrans ((rem_of_eq ?_).eqTrans
    (rem_of_lt (Common.pos_of_one_le q) (row_lt _ _ _ _ hp)))
  ipra_eval [decodeCell,subst_row,subst_transpose,subst_squareBlock]

theorem fieldDecode_rectangle (h : Γ ⊢[PRAAx] valid p f H)
    (ha : Γ ⊢[PRAAx] lt A (size (pw p f) r s)) :
    Γ ⊢[PRAAx] fieldDecode p f r s (fieldRectangle p f H r s A) ≐ A := by
  refine ext (pw_one_le (pos h) _) (fieldDecode_lt _ _ _ _ (pos h)) ha ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [h] using [subst_entry,subst_valid,subst_fieldDecode,subst_fieldRectangle]
  exact (fieldDecode_at _ _ (pos h) hi hj).eqTrans (fieldRectangle_read _ h hi hj)

private theorem decoded_block (h : Γ ⊢[PRAAx] valid p f H)
    (e : Γ ⊢[PRAAx] mul p (f*r) (f*r) (f*s) (dualBlocks p f H r) Y ≐
      mul p (f*r) (f*s) (f*s) Y (dualBlocks p f H s))
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p f r s (fieldRectangle p f H r s (fieldDecode p f r s Y)) i j ≐
      squareBlock p f r s Y i j := by
  have hp := pos h
  have hb : Γ ⊢[PRAAx] lt (companionMatrix p f H) (size p f f) := matrix_lt _ h
  have comm := dual_block_commutes hp h.andE₂.andE₁ hb e hi hj
  have a := rowChart_decode hp (field_chart h) (transpose_lt _ _ _ hp) comm
  refine (fieldRectangle_block _ h hi hj).eqTrans ?_
  ipra_rw [fieldDecode_at f Y hp hi hj] using [subst_transpose,subst_multiplicationMatrix]
  exact (transpose_eq _ _ _ ((scalarMatrix_at _ _ _ _).eqSymm.eqTrans a)).eqTrans
    (transpose_transpose hp (squareBlock_lt _ _ _ _ _ _ hp))

theorem fieldRectangle_decode (h : Γ ⊢[PRAAx] valid p f H)
    (hy : Γ ⊢[PRAAx] lt Y (size p (f*r) (f*s)))
    (e : Γ ⊢[PRAAx] mul p (f*r) (f*r) (f*s) (dualBlocks p f H r) Y ≐
      mul p (f*r) (f*s) (f*s) Y (dualBlocks p f H s)) :
    Γ ⊢[PRAAx] fieldRectangle p f H r s (fieldDecode p f r s Y) ≐ Y := by
  refine ext_squareBlocks (pos h) h.andE₂.andE₁ (fieldRectangle_lt _ _ _ h) hy ?_
  unfold agreeSquareBlocks agreeSquareRow
  ipra_enter [hi,hj] with [h,e] using [subst_valid,subst_mul,subst_dualBlocks,
    subst_squareBlock,subst_fieldRectangle,subst_fieldDecode]
  exact decoded_block h e hi hj

#print axioms fieldDecode_lt
#print axioms fieldDecode_at
#print axioms fieldDecode_rectangle
#print axioms fieldRectangle_decode

end LeanProofs.IPRA.Algebra.FiniteFields
