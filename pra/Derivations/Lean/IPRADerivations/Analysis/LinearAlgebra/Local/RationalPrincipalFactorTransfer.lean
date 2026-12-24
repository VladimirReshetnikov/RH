import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyIdentity
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNormalization
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalInclusion

/-! # Transport a right factor through a common multiplier

Suppose XY = bZ and XP = bQ. Any right factor from Y to P
also takes Z to Q when b is positive. When multiplication by X
is injective, the converse holds with the very same factor. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_refl)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul_congr_left matMul_congr_right)
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq vecZero_zeroMat matEq_zeroMat_of_vecZero)
open RationalSelectedTests (algMul_assoc)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg regRep regRep_scale algMul regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y Z P Q U b : PTm n}

theorem image_live (field : Γ ⊢[PRAAx] isRatField E e d)
    (lx : Γ ⊢[PRAAx] neg (vecZero X d)) (ly : Γ ⊢[PRAAx] neg (vecZero Y d))
    (h : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one) :
    Γ ⊢[PRAAx] neg (vecZero Z d) := by
  have zero : Γ ⊢[PRAAx] matEq (scaleMat (natCode b) (zeroMat d one) d one) (zeroMat d one) d one :=
    by ipra_mat_expr
  refine .impI ((product_live field lx ly).wk.impE (vecZero_congr_matEq ?_ (vecZero_zeroMat d)))
  exact matEq_symm (ipra_chain matEq_trans [h.wk,
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_zeroMat_of_vecZero Prf.hyp0),zero.wk])

theorem right_factor_image (U : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (h : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d X (algMul E d Y U))
      (scaleMat (natCode b) (algMul E d Z U) d one) d one := by
  have a := matEq_trans (regRep_congr_matEq (E := E) h) (regRep_scale (natCode b) E d Z)
  exact ipra_chain matEq_trans [matEq_symm (algMul_assoc alg X Y U),
    matMul_congr_left U d d one a, scaleMat_mul_right (natCode b) (regRep E d Z) U d d one]

theorem right_factor_transfer (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one)
    (k : Γ ⊢[PRAAx] matEq (algMul E d X P) (scaleMat (natCode b) Q d one) d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d Y U) P d one) :
    Γ ⊢[PRAAx] matEq (algMul E d Z U) Q d one := by
  apply cancel_scale hb
  exact ipra_chain matEq_trans [matEq_symm (right_factor_image U alg h),
    matMul_congr_right (regRep E d X) d d one eq, k]

theorem right_factor_reflect (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (nx : Γ ⊢[PRAAx] le one (norm E d X))
    (h : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one)
    (k : Γ ⊢[PRAAx] matEq (algMul E d X P) (scaleMat (natCode b) Q d one) d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d Z U) Q d one) :
    Γ ⊢[PRAAx] matEq (algMul E d Y U) P d one := by
  apply cancel_left nx
  exact ipra_chain matEq_trans [right_factor_image U alg h,
    scaleMat_congr_matEq (rationalEq_refl _) eq, matEq_symm k]

#print axioms image_live
#print axioms right_factor_image
#print axioms right_factor_transfer
#print axioms right_factor_reflect

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
