import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSelector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSmith

/-! # A nonzero row of field blocks has full row rank

Each block of a row factoring through B also factors through B.
If B is singular, the field axiom forces every such block to vanish. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockMatrices (subst_subMat)
open RationalBlockSchur (blk subst_blk matEq_of_blk blk_zeroMat)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open private lt_one_eq_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h k A B Y j : PTm n}

theorem row_block_factor (eq : Γ ⊢[PRAAx] matEq A (matMul B Y h h (k*h)) h (k*h))
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] matEq (blk A zero j h)
      (matMul B (matMul Y (selector k h j) h (k*h) h) h h h) h h := by
  unfold blk
  ipra_rw [zero_mul h] using [subst_matEq,subst_subMat]
  exact matEq_trans (matEq_symm (column A h h hj))
    (matEq_trans (matMul_congr_left _ h (k*h) h eq) (matMul_assoc B Y _ h h (k*h) h))

private theorem zero_block (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a one k h A)
    (eq : Γ ⊢[PRAAx] matEq A (matMul B Y h h (k*h)) h (k*h))
    (sing : Γ ⊢[PRAAx] isNonzero (determinant B h) ≐ zero)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] matEq (blk A zero j h) (zeroMat h h) h h := by
  have prod := rationalEq_trans (determinant_congr_matEq _ _ _ (row_block_factor eq hj))
    (determinant_matMul _ _ _)
  ipra_rcases isRatField_zero_or_nonzero_inRegAlg field (isBlockAlgMat_at ha (le_refl one) hj)
    as hit | nz with [prod,sing]
  · exact hit
  have nb := ((nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq nz (rationalEq_symm prod))).andE₁
  exact .botE _ ((Common.ne_of_lt (le_refl one)).impE (sing.eqSymm.eqTrans (isNonzero_one_of_nonzero nb)))

theorem row_factor (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a one k h A)
    (eq : Γ ⊢[PRAAx] matEq A (matMul B Y h h (k*h)) h (k*h)) :
    Γ ⊢[PRAAx] matEq A (zeroMat h (k*h)) h (k*h) ⋎ nonzero (determinant B h) := by
  ipra_rcases isNonzero_cases (determinant B h) as sing | nz with [field,ha,eq]
  · have zeroRow : ((isNonzero (determinant B h) ≐ zero) :: Γ) ⊢[PRAAx]
        matEq A (zeroMat (one*h) (k*h)) (one*h) (k*h) := by
      apply matEq_of_blk
      ipra_enter [hi,hj] with [field,ha,eq,sing] using [subst_isRatField,subst_isBlockAlgMat,
        subst_matEq,subst_matMul,subst_isNonzero,subst_determinant,subst_blk,subst_zeroMat]
      refine matEq_trans ?_ (matEq_symm (blk_zeroMat _ _ _ _ _ hi hj))
      ipra_rw [lt_one_eq_zero hi] using [subst_matEq,subst_blk]
      exact zero_block field ha eq sing hj
    ipra_rw [one_mul h] at zeroRow using [subst_matEq,subst_zeroMat]
    exact .orI₁ zeroRow
  exact .orI₂ (nonzero_of_isNonzero_one nz)

#print axioms row_factor

end LeanProofs.IPRA.Analysis.RationalBlockRank
