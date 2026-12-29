import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicPencil
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Translation by a repeated rational block

Evaluating the block pencil of A at tI − Z gives the ordinary pencil
of A + I ⊗ Z at t. The identity holds for every square block Z. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matNeg subst_matNeg matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matKron_id
  matKron_scale_right matKron_add_right matKron_neg_right)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat scaleMat scaleMat_congr_matEq scaleMat_eq_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockShift (Z m h : PTm n) := matKron (identityMat m) Z m m h h

def blockTranslate (A Z m h : PTm n) := matAdd A (blockShift Z m h) (m*h) (m*h)

def fieldPencil (A T m h : PTm n) :=
  matAdd (blockShift T m h) (matNeg A (m*h) (m*h)) (m*h) (m*h)

ipra_subst blockShift [subst_matKron,subst_identityMat]
ipra_subst blockTranslate [subst_matAdd,subst_blockShift]
ipra_subst fieldPencil [subst_matAdd,subst_blockShift,subst_matNeg]

private theorem scaled_identity (t m : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat t (identityMat m) m m) (scalarMat t m) m m :=
  matEq_trans (scaleMat_eq_mul_left t (identityMat m) m m) (matMul_id_right _ _ _)

theorem blockShift_scalarMat (m h t : PTm n) :
    Γ ⊢[PRAAx] matEq (blockShift (scalarMat t h) m h) (scalarMat t (m*h)) (m*h) (m*h) :=
  ipra_chain matEq_trans [
    matKron_congr_matEq (matEq_refl (identityMat m) m m) (matEq_symm (scaled_identity t h)),
    matKron_scale_right t (identityMat m) (identityMat h) m m h h,
    scaleMat_congr_matEq (rationalEq_refl t) (matKron_id m h),scaled_identity t (m*h)]

theorem blockShift_pencilAt (Z m h t : PTm n) :
    Γ ⊢[PRAAx] matEq (blockShift (pencilAt Z h t) m h)
      (pencilAt (blockShift Z m h) (m*h) t) (m*h) (m*h) :=
  matEq_trans (matKron_add_right (identityMat m) (scalarMat t h) (matNeg Z h h) m m h h)
    (matAdd_congr_matEq (blockShift_scalarMat m h t) (matKron_neg_right (identityMat m) Z m m h h))

theorem fieldPencil_translate (A Z m h t : PTm n) :
    Γ ⊢[PRAAx] matEq (fieldPencil A (pencilAt Z h t) m h)
      (pencilAt (blockTranslate A Z m h) (m*h) t) (m*h) (m*h) := by
  refine matEq_trans (matAdd_congr_matEq (blockShift_pencilAt Z m h t)
    (matEq_refl (matNeg A (m*h) (m*h)) (m*h) (m*h))) ?_
  unfold pencilAt blockTranslate
  ipra_mat_expr

#print axioms blockShift_scalarMat
#print axioms blockShift_pencilAt
#print axioms fieldPencil_translate

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
