import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRetractionDual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeAxisColumns

/-! # Testing a modular matrix on a basis of rows -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_mul integer_identity subst_integerRect)
open RationalLocalOptimalCarry (transpose_transpose)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol colOfMat colOfMat_at matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a d X Y U V i j : PTm n}

def stdRow (d i : PTm n) := transpose (stdCol d i) d one

def readRow (U d a i : PTm n) := matMul (stdRow d i) U one d a

ipra_subst stdRow [subst_transpose,subst_stdCol]
ipra_subst readRow [subst_matMul,subst_stdRow]

theorem integer_stdRow (hi : Γ ⊢[PRAAx] lt i d) : Γ ⊢[PRAAx] integerRect (stdRow d i) one d :=
  integer_transpose (integer_column (integer_identity d) hi)

theorem integer_readRow (u : Γ ⊢[PRAAx] integerRect U d a)
    (hi : Γ ⊢[PRAAx] lt i d) : Γ ⊢[PRAAx] integerRect (readRow U d a i) one a :=
  integer_mul (integer_stdRow hi) u

theorem readRow_digit (hp : Γ ⊢[PRAAx] le one p) (u : Γ ⊢[PRAAx] integerRect U d a)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j a) :
    Γ ⊢[PRAAx] digit p (cell (readRow U d a i) zero j) ≐ digit p (cell U i j) := by
  have z : Γ ⊢[PRAAx] lt zero one := le_refl one
  have t := integer_transpose u
  have c := integer_column (Γ := Γ) (integer_identity d) hi
  have col := rectKey_congr hp (integer_mul t c) (integer_column t hi)
    (matMul_stdCol (transpose U d a) a d i hi)
  have back := rectKey_congr hp (integer_transpose (integer_transpose c)) c
    (transpose_transpose (stdCol d i) d one)
  have e := (rectKey_transpose_mul hp (integer_stdRow hi) u).eqTrans
    ((rectKey_mul_left hp t (integer_transpose (integer_stdRow hi)) c back).eqTrans col)
  have v := rectKey_entry hp e hj z
  unfold readRow
  ipra_rw [transpose_lookup (matMul (stdRow d i) U one d a) one a j zero hj z,
    colOfMat_at (transpose U d a) i a j hj,
    transpose_lookup U d a j i hj hi] at v using [subst_digit]
  exact v

theorem readRow_product (hp : Γ ⊢[PRAAx] le one p) (u : Γ ⊢[PRAAx] integerRect U d a)
    (x : Γ ⊢[PRAAx] integerRect X a a) (y : Γ ⊢[PRAAx] integerRect Y a a)
    (hi : Γ ⊢[PRAAx] lt i d)
    (h : Γ ⊢[PRAAx] rectKey (matMul U X d a a) d a p ≐ rectKey (matMul U Y d a a) d a p) :
    Γ ⊢[PRAAx] rectKey (matMul (readRow U d a i) X one a a) one a p ≐
      rectKey (matMul (readRow U d a i) Y one a a) one a p := by
  have r := integer_stdRow hi
  exact (rectKey_assoc hp r u x).eqTrans ((rectKey_mul_left hp r (integer_mul u x) (integer_mul u y) h).eqTrans
    (rectKey_assoc hp r u y).eqSymm)

def rowTests (U X Y p a : PTm n) :=
  let s := Syn.shift a
  let z := readRow (Syn.shift U) s s (var 0)
  Fm.all (lt (var 0) s ⟶
    rectKey (matMul z (Syn.shift X) one s s) one s (Syn.shift p) ≐
      rectKey (matMul z (Syn.shift Y) one s s) one s (Syn.shift p))

ipra_subst rowTests [Syn.subst_shift,Syn.shift_subst,subst_readRow,subst_rectKey,subst_matMul]

theorem rowTests_at (ok : Γ ⊢[PRAAx] rowTests U X Y p a) (hi : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] rectKey (matMul (readRow U a a i) X one a a) one a p ≐
      rectKey (matMul (readRow U a a i) Y one a a) one a p := by
  ipra_elim ok at i with [hi] using [rowTests,subst_readRow,subst_rectKey,subst_matMul]

theorem rectKey_of_rows (hp : Γ ⊢[PRAAx] le one p) (u : Γ ⊢[PRAAx] integerRect U a a)
    (unit : Γ ⊢[PRAAx] unitAt U p a) (x : Γ ⊢[PRAAx] integerRect X a a)
    (y : Γ ⊢[PRAAx] integerRect Y a a) (h : Γ ⊢[PRAAx] rowTests U X Y p a) :
    Γ ⊢[PRAAx] rectKey X a a p ≐ rectKey Y a a p := by
  apply rectKey_cancel hp u unit x y
  apply eq_of_readDigit hp (rectKey_lt _ _ _ hp) (rectKey_lt _ _ _ hp)
  unfold sameDigits
  ipra_enter [hi,hj] with [hp,u,x,y,h] using [subst_integerRect,subst_rowTests,subst_readDigit,
    subst_rectKey,subst_matMul]
  have r := integer_stdRow hi
  have e := (rectKey_assoc hp r u x).eqSymm.eqTrans ((rowTests_at h hi).eqTrans (rectKey_assoc hp r u y))
  have col := rectKey_entry hp e (show _ ⊢[PRAAx] lt zero one from le_refl one) hj
  exact (readDigit_key _ hp hi hj).eqTrans ((readRow_digit hp (integer_mul u x) hi hj).eqSymm.eqTrans
    (col.eqTrans ((readRow_digit hp (integer_mul u y) hi hj).eqTrans (readDigit_key _ hp hi hj).eqSymm)))

#print axioms rectKey_of_rows

end LeanProofs.IPRA.Analysis.RationalLatticeBox
