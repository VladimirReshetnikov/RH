import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticPowers

/-! # Changing the outer basis in every block

The full matrix gives the same blocks as separate basis changes.
Changing an inverse pair and clearing both matrices by the same
factor gives a product equal to its square times the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockSchur (blk blk_congr blk_scaleMat)
open RationalDivision (rationalEq_refl)
open RationalDoubleCoset (point subst_point)
open RationalKroneckerProduct (matKron subst_matKron outer_identity)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq)
open RationalMatrixValuation (nat_scale_mul)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric blockMetric_inverse_pair
  blk_mul_blockMetric_left blk_mul_blockMetric_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B L R m J U i j : PTm n}

theorem RationalMatrixScaling.scaled_conjugate_inverse (c d : PTm n)
    (l : Γ ⊢[PRAAx] matEq (matMul L R m m m) (identityMat m) m m)
    (r : Γ ⊢[PRAAx] matEq (matMul R L m m m) (identityMat m) m m)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m) :
    let f := fun x W => scaleMat (natCode x) (matMul L (matMul W R m m m) m m m) m m
    Γ ⊢[PRAAx] matEq (matMul (f c A) (f d B) m m m)
      (scaleMat (natCode (c*d)) (identityMat m) m m) m m := by
  dsimp only
  refine matEq_trans (scaleMat_mul_right _ _ _ _ _ _) ?_
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left _ _ _ _ _ _)) ?_
  refine matEq_trans (nat_scale_mul _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) ?_)
  ipra_mat_mul [r,ab,l]

namespace RationalQuadratic

def changedMatrix (J c W U m : PTm n) :=
  let b := fun X => blockMetric (matKron X (identityMat two) m m two two) U (m*two)
  let N := U*(m*two)
  scaleMat (natCode c) (matMul (b (ratInv J m)) (matMul W (b J) N N N) N N N) N N

ipra_subst changedMatrix [subst_scaleMat,subst_natCode,subst_matMul,subst_blockMetric,
  subst_matKron,subst_identityMat,subst_ratInv]

def basisMatrix (F : PTm 2) (J U m D t p : PTm n) :=
  changedMatrix J (basisScale F J U m D t) (point F p D (U*(two*m)) t) U m

ipra_subst basisMatrix [subst_changedMatrix,subst_basisScale,subst_point]

theorem changed_matrix_blk (J c W m : PTm n)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] matEq (blk (changedMatrix J c W U m) i j (m*two))
      (changedBlock J c (blk W i j (two*m)) m) (m*two) (m*two) := by
  refine matEq_trans (blk_scaleMat _ _ _ _ _ _ _ hi hj) (scaleMat_congr_matEq (rationalEq_refl _) ?_)
  refine matEq_trans (blk_mul_blockMetric_left _ _ _ _ _ _ _ hi hj) (matMul_congr_right _ _ _ _ ?_)
  refine matEq_trans (blk_mul_blockMetric_right _ _ _ _ _ _ _ hi hj) (matMul_congr_left _ _ _ _ ?_)
  exact matEq_of_eq (blk_congr (.eqRefl W) (.eqRefl i) (.eqRefl j) (mul_comm m two))

theorem basis_matrix_blk (F : PTm 2) (J m D t p : PTm n)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] matEq (blk (basisMatrix F J U m D t p) i j (m*two))
      (basisBlock F J U m D t p i j) (m*two) (m*two) :=
  changed_matrix_blk J (basisScale F J U m D t) (point F p D (U*(two*m)) t) m hi hj

theorem changed_matrix_product (U c : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant J m))
    (inv : Γ ⊢[PRAAx] matEq (matMul A B (U*(two*m)) (U*(two*m)) (U*(two*m)))
      (identityMat (U*(two*m))) (U*(two*m)) (U*(two*m))) :
    let N := U*(m*two)
    Γ ⊢[PRAAx] matEq (matMul (changedMatrix J c A U m) (changedMatrix J c B U m) N N N)
      (scaleMat (natCode (c*c)) (identityMat N) N N) N N := by
  ipra_rw [mul_comm two m] at inv using [subst_matEq,subst_matMul,subst_identityMat]
  exact RationalMatrixScaling.scaled_conjugate_inverse c c
    (blockMetric_inverse_pair U (outer_identity two (ratInv_mul_left J m nz)))
    (blockMetric_inverse_pair U (outer_identity two (ratInv_mul_right J m nz))) inv

#print axioms RationalMatrixScaling.scaled_conjugate_inverse
#print axioms subst_changedMatrix
#print axioms subst_basisMatrix
#print axioms changed_matrix_blk
#print axioms basis_matrix_blk
#print axioms changed_matrix_product

end RationalQuadratic
end LeanProofs.IPRA.Analysis
