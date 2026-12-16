import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTail
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Testing a linear map on the integral coordinate vectors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalIntegralBlocks (integerRect integer_identity)
open RationalKernelTail (integer_submatrix)
open RationalLocalDefect (matMul_subMat_cols)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec subst_colVec colVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m i j : PTm n}

def killsColumns (A m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    matEq (matMul (Syn.shift A) (colVec (identityMat (Syn.shift m)) (Syn.shift m) (var 0))
      (Syn.shift m) (Syn.shift m) one) (zeroMat (Syn.shift m) one) (Syn.shift m) one)

ipra_subst killsColumns [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_colVec,subst_identityMat,subst_zeroMat]

theorem identity_column_integral (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] integerRect (colVec (identityMat m) m i) m one := by
  have rows := le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl (Γ := Γ) m)
  exact integer_submatrix rows (by ipra_le! with [hi]) (integer_identity m)

private theorem entry_zero (h : Γ ⊢[PRAAx] killsColumns A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (identityMat m) m m m) i j) (cell (zeroMat m m) i j) := by
  have kill : Γ ⊢[PRAAx] matEq (matMul A (colVec (identityMat m) m j) m m one)
      (zeroMat m one) m one := by
    ipra_elim h at j with [hj] using [killsColumns,subst_matEq,subst_matMul,subst_colVec,
      subst_identityMat,subst_zeroMat]
  have fit : Γ ⊢[PRAAx] le (j+one) m := by ipra_le! with [hj]
  have col := matEq_trans (matEq_symm (matMul_subMat_cols A (identityMat m) m m j one m fit)) kill
  have ho : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact rationalEq_trans (rationalEq_of_eq (colVec_at _ m j i hi).eqSymm)
    (rationalEq_trans (matEq_at col hi ho)
      (rationalEq_of_eq ((zeroMat_at _ _ _ _ hi ho).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)))

theorem vanishes_on_columns (h : Γ ⊢[PRAAx] killsColumns A m) :
    Γ ⊢[PRAAx] matEq A (zeroMat m m) m m := by
  refine matEq_trans (matEq_symm (matMul_id_right A m m)) ?_
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_rationalEq,subst_killsColumns,subst_matMul,
    subst_identityMat,subst_zeroMat]
  exact entry_zero h hi hj

#print axioms identity_column_integral
#print axioms vanishes_on_columns

end LeanProofs.IPRA.Analysis.RationalLatticeBox
