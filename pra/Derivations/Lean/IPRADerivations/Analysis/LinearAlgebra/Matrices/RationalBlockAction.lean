import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Scalar action on block matrices over a commutative rational algebra

Every block commutes with a regular scalar. Applying this one block at
a time moves the same scalar from the target to the source. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_at subst_isBlockAlgMat)
open RationalBlockMatrices (subst_subMat)
open RationalBlockSchur (blk subst_blk matEq_of_blk)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (subMat_full)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  regRep_comm blockMetric subst_blockMetric blk_blockMetric_diag blk_mul_blockMetric_left
  blk_mul_blockMetric_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h u v W Z : PTm n}

theorem regular_comm (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hz : Γ ⊢[PRAAx] inRegAlg E a h Z) :
    Γ ⊢[PRAAx] matEq (matMul W Z h h h) (matMul Z W h h h) h h := by
  unfold inRegAlg at hw hz
  have left := matEq_trans (matMul_congr_left Z h h h hw) (matMul_congr_right _ h h h hz)
  have right := matEq_trans (matMul_congr_left W h h h hz) (matMul_congr_right _ h h h hw)
  exact matEq_trans left (matEq_trans (regRep_comm E a h _ _ alg) (matEq_symm right))

theorem reg_commute (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hz : Γ ⊢[PRAAx] isBlockAlgMat E a u v h Z) :
    Γ ⊢[PRAAx] matEq (matMul (blockMetric W u h) Z (u*h) (u*h) (v*h))
      (matMul Z (blockMetric W v h) (u*h) (v*h) (v*h)) (u*h) (v*h) := by
  apply matEq_of_blk
  ipra_enter [hr,hc] with [alg,hw,hz] using [subst_isCommRatAlg,subst_inRegAlg,
    subst_isBlockAlgMat,subst_matEq,subst_matMul,subst_blockMetric,subst_blk]
  have comm := regular_comm alg hw (isBlockAlgMat_at hz hr hc)
  exact matEq_trans (blk_mul_blockMetric_left _ _ _ _ _ _ _ hr hc)
    (matEq_trans comm (matEq_symm (blk_mul_blockMetric_right _ _ _ _ _ _ _ hr hc)))

theorem blockMetric_one (W h : PTm n) :
    Γ ⊢[PRAAx] matEq (blockMetric W one h) W h h := by
  have diag := blk_blockMetric_diag (Γ := Γ) W one h zero zero (le_refl one) (le_refl one) (.eqRefl zero)
  unfold blk at diag
  ipra_rw [zero_mul h] at diag using [subst_matEq,subst_subMat]
  exact matEq_trans (matEq_symm (subMat_full _ h h)) diag

theorem reg_commute_column (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hz : Γ ⊢[PRAAx] isBlockAlgMat E a u one h Z) :
    Γ ⊢[PRAAx] matEq (matMul (blockMetric W u h) Z (u*h) (u*h) h)
      (matMul Z W (u*h) h h) (u*h) h := by
  have comm := reg_commute alg hw hz
  ipra_rw [one_mul h] at comm using [subst_matEq,subst_matMul]
  exact matEq_trans comm (matMul_congr_right Z (u*h) h h (blockMetric_one W h))

#print axioms reg_commute
#print axioms reg_commute_column

end LeanProofs.IPRA.Analysis.RationalBlockRank
