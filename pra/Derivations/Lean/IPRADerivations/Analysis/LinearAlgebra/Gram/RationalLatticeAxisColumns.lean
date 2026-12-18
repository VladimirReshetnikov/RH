import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRestrictionFlags
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeCodeRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTail

/-! # Reading individual entries from fixed rows and columns

An axis is specified by an integral combination of the columns of
the frame or of the transposed dual frame, modulo the level. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eqb_comm')
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_mul integer_identity subst_integerRect)
open RationalKernelTail (integer_submatrix)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol colOfMat colOfMat_at matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C X p d t i j : PTm n}

def axisOf (A C p d t j : PTm n) :=
  integerRect C t one ⋏
    rectKey (matMul A C d t one) d one p ≐ rectKey (stdCol d j) d one p

ipra_subst axisOf [subst_integerRect,subst_rectKey,subst_matMul,subst_stdCol]

theorem integer_column (x : Γ ⊢[PRAAx] integerRect X d t) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] integerRect (colOfMat X j d) d one :=
  integer_submatrix (le_congr (zero_add d).eqSymm (.eqRefl d) (le_refl d))
    (le_congr (succ_eq_add_one j) (.eqRefl t) hj) x

theorem fixes_axis (hp : Γ ⊢[PRAAx] le one p) (x : Γ ⊢[PRAAx] integerRect X d d)
    (a : Γ ⊢[PRAAx] integerRect A d t) (f : Γ ⊢[PRAAx] fixesColumns A X p d t)
    (v : Γ ⊢[PRAAx] axisOf A C p d t j) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rectKey (colOfMat X j d) d one p ≐ rectKey (stdCol d j) d one p := by
  have e := integer_column (Γ := Γ) (integer_identity d) hj
  have c := v.andE₁
  exact (rectKey_congr hp (integer_mul x e) (integer_column x hj) (matMul_stdCol X d d j hj)).eqSymm.eqTrans
    ((rectKey_mul_left hp x e (integer_mul a c) v.andE₂.eqSymm).eqTrans
      ((rectKey_assoc hp x a c).eqSymm.eqTrans
        ((rectKey_mul_right hp (integer_mul x a) a c f).eqTrans v.andE₂)))

theorem fixed_column_digit (hp : Γ ⊢[PRAAx] le two p) (x : Γ ⊢[PRAAx] integerRect X d d)
    (a : Γ ⊢[PRAAx] integerRect A d t) (f : Γ ⊢[PRAAx] fixesColumns A X p d t)
    (v : Γ ⊢[PRAAx] axisOf A C p d t j) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit p (cell X i j) ≐ eqb i j := by
  have pos := le_trans Common.one_le_two hp
  have e := rectKey_entry pos (fixes_axis pos x a f v hj) hi (show Γ ⊢[PRAAx] lt zero one from le_refl _)
  unfold stdCol at e
  ipra_rw [colOfMat_at X j d i hi,colOfMat_at (identityMat d) j d i hi] at e using [subst_digit]
  exact e.eqTrans (identity_digit hp hi hj)

theorem fixed_row_digit (hp : Γ ⊢[PRAAx] le two p) (x : Γ ⊢[PRAAx] integerRect X d d)
    (a : Γ ⊢[PRAAx] integerRect A t d) (f : Γ ⊢[PRAAx] fixesRows A X p d t)
    (v : Γ ⊢[PRAAx] axisOf (transpose A t d) C p d t i)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit p (cell X i j) ≐ eqb i j := by
  have e := fixed_column_digit hp (integer_transpose x) (integer_transpose a)
    (fixesRows_transpose (le_trans Common.one_le_two hp) x a f) v hj hi
  ipra_rw [transpose_lookup X d d j i hj hi] at e using [subst_digit]
  exact e.eqTrans (eqb_comm' _ _)

#print axioms fixed_column_digit
#print axioms fixed_row_digit

end LeanProofs.IPRA.Analysis.RationalLatticeBox
