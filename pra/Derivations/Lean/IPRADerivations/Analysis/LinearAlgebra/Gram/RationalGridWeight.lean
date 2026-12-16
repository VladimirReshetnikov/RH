import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Reading an entry of the repeated weighted product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockSchur (blk blk_scaleMat blk_congr_matEq)
open RationalBlockTriangular (transpose_identityMat)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (transpose_matKron matKron_congr_matEq)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalSkew (weighted)
open RationalStarAlgebraTraceForm (blockMetric blk_mul_blockMetric_left blk_mul_blockMetric_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j N : PTm n}

theorem weighted_blk (M δ X h : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let K := blockMetric δ N h
    let r := N*h
    Γ ⊢[PRAAx] matEq (blk (scaleMat (natCode M) (weighted K X K r r) r r) i j h)
      (scaleMat (natCode M) (weighted δ (blk X i j h) δ h h) h h) h h := by
  intro K r
  have tr := matEq_trans (transpose_matKron (Γ := Γ) (identityMat N) δ N N h h)
    (matKron_congr_matEq (transpose_identityMat N) (matEq_refl _ h h))
  refine matEq_trans (blk_scaleMat _ _ N N h i j hi hj) (scaleMat_congr_matEq (rationalEq_refl _) ?_)
  refine matEq_trans (blk_congr_matEq (matMul_congr_left (matMul X K r r r) r r r tr) hi hj) ?_
  refine matEq_trans (blk_mul_blockMetric_left _ _ N N h i j hi hj) ?_
  exact matMul_congr_right _ h h h (blk_mul_blockMetric_right X δ N N h i j hi hj)

#print axioms weighted_blk

end LeanProofs.IPRA.Analysis.RationalGrid
