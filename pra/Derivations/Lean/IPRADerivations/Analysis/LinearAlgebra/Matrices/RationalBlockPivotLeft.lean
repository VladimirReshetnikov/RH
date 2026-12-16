import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSelector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # A left inverse from a pivot in a single field column

The regular representation of a field element is either zero or
invertible. A failed pivot scan therefore certifies a zero column.
On success, read the pivot rows and invert the selected block. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockSchur (blk subst_blk matEq_of_blk blk_zeroMat)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalLocalDefect (matEq_subMat matMul_subMat_rows)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (subMat_full)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left subst_ratInv)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg inRegAlg_congr_matEq inRegAlg_ratInv)
open private lt_one_eq_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E uAlg h Z u i : PTm n}

private theorem zero_at (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hz : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u one h Z)
    (miss : Γ ⊢[PRAAx] firstBlockPivot Z u h ≐ u)
    (hi : Γ ⊢[PRAAx] lt i u) :
    Γ ⊢[PRAAx] matEq (blk Z i zero h) (zeroMat h h) h h := by
  have all := firstBlockPivot_eq_all_zero Z u h miss
  refine isRatField_matEq_zero_of_isNonzero_zero hF (isBlockAlgMat_at hz hi (le_refl one)) ?_
  ipra_elim all at i with [hi] using [subst_isNonzero,subst_determinant,subst_blk]

theorem pivot_zero (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hz : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u one h Z)
    (miss : Γ ⊢[PRAAx] firstBlockPivot Z u h ≐ u) :
    Γ ⊢[PRAAx] matEq Z (zeroMat (u*h) h) (u*h) h := by
  have eq : Γ ⊢[PRAAx] matEq Z (zeroMat (u*h) (one*h)) (u*h) (one*h) := by
    apply matEq_of_blk
    ipra_enter [hi,hj] with [hF,hz,miss] using
      [subst_isRatField,subst_isBlockAlgMat,subst_firstBlockPivot,subst_matEq,subst_blk,subst_zeroMat]
    refine matEq_trans ?_ (matEq_symm (blk_zeroMat _ one _ _ _ hi hj))
    ipra_rw [lt_one_eq_zero hj] using [subst_matEq,subst_blk]
    exact zero_at hF hz miss hi
  ipra_rw [one_mul h] at eq using [subst_matEq,subst_zeroMat]
  exact eq

theorem single_in_field {A : PTm n} (ha : Γ ⊢[PRAAx] inRegAlg E uAlg h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg one one h A := by
  unfold isBlockAlgMat
  ipra_enter [hi,hj] with [ha] using [subst_inRegAlg,subst_blk]
  refine inRegAlg_congr_matEq (matEq_symm ?_) ha
  unfold blk
  ipra_rw [lt_one_eq_zero hi,lt_one_eq_zero hj,zero_mul] using [subst_matEq,subst_subMat]
  exact subMat_full _ _ _

theorem row_block (Z h : PTm n) (hi : Γ ⊢[PRAAx] lt i u) :
    Γ ⊢[PRAAx] matEq (matMul (rowSelector u h i) Z h (u*h) h) (blk Z i zero h) h h := by
  have fit : Γ ⊢[PRAAx] le (i*h+h) (u*h) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right h hi)
  unfold blk
  ipra_rw [zero_mul h] using [subst_matEq,subst_subMat]
  exact matEq_trans (matMul_subMat_rows (identityMat (u*h)) Z (i*h) h (u*h) (u*h) h fit)
    (matEq_subMat fit (le_congr (zero_add h).eqSymm (.eqRefl h) (le_refl h))
      (matMul_id_left Z (u*h) h))

def pivotLeft (Z u h : PTm n) :=
  let i := firstBlockPivot Z u h
  matMul (ratInv (blk Z i zero h) h) (rowSelector u h i) h h (u*h)

ipra_subst pivotLeft [subst_matMul,subst_ratInv,subst_blk,subst_firstBlockPivot,subst_rowSelector]

theorem pivot_success (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hz : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u one h Z)
    (hit : Γ ⊢[PRAAx] lt (firstBlockPivot Z u h) u) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg one u h (pivotLeft Z u h) ⋏
      matEq (matMul (pivotLeft Z u h) Z h (u*h) h) (identityMat h) h h := by
  let i := firstBlockPivot Z u h
  let A := blk Z i zero h
  have ha := (isRatField_comm hF).andE₁
  have nz := firstBlockPivot_lt_nonzero Z u h hit
  have inv := inRegAlg_ratInv ha (isBlockAlgMat_at hz hit (le_refl one)) nz
  have field := isBlockAlgMat_matMul ha (single_in_field inv) (row_in_field ha hit)
  ipra_rw [one_mul h] at field using [subst_isBlockAlgMat,subst_matMul]
  refine .andI field (matEq_trans (matMul_assoc (ratInv A h) (rowSelector u h i) Z h h (u*h) h) ?_)
  exact matEq_trans (matMul_congr_right _ h h h (row_block Z h hit)) (ratInv_mul_left A h nz)

#print axioms pivot_zero
#print axioms pivot_success

end LeanProofs.IPRA.Analysis.RationalBlockRank
