import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Field dichotomy through a scaled change of coordinates

If multiplication by Jx vanishes, evaluation at the field unit gives
Jx = 0. Otherwise the product on the right is nonsingular, so each
factor on the left has nonzero determinant. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isRatField_zero_or_nonzero_regRep)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero nonzero_iff_of_rationalEq nonzero_multiply nonzero_right)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (algNorm regRep algCoords_regRep regRep_congr_matEq regRep_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_field_test {F a E e J d x : PTm n}
    (fld : Γ ⊢[PRAAx] isRatField F a d)
    (pj : Γ ⊢[PRAAx] nonzero (determinant J d))
    (eq : Γ ⊢[PRAAx] matEq
      (matMul (matMul (regRep F d (matMul J e d d one)) J d d d) (regRep E d x) d d d)
      (matMul (regRep F d (matMul J x d d one)) J d d d) d d) :
    Γ ⊢[PRAAx] matEq (regRep E d x) (zeroMat d d) d d ⋎ nonzero (algNorm E d x) := by
  have read := algCoords_regRep F a d (matMul J x d d one) fld.andE₁.andE₁
  ipra_cases isRatField_zero_or_nonzero_regRep fld (matMul J x d d one) as [hz,nz] with [read,pj,eq]
  · have hx := cancel_left pj (ipra_chain matEq_trans [matEq_symm read,
      matMul_congr_left a d d one hz, matMul_zero_left d d one a,
      matEq_symm (matMul_zero_right d d one J)])
    exact .orI₁ (matEq_trans (regRep_congr_matEq hx) (regRep_zero E d))
  · let S := regRep F d (matMul J x d d one)
    let L := matMul (regRep F d (matMul J e d d one)) J d d d
    have right := (nonzero_iff_of_rationalEq (determinant_matMul S J d)).iffMpr
      (nonzero_multiply nz pj)
    have left := (nonzero_iff_of_rationalEq (determinant_congr_matEq _ _ d eq)).iffMpr right
    exact .orI₂ (nonzero_right
      ((nonzero_iff_of_rationalEq (determinant_matMul L (regRep E d x) d)).iffMp left))

#print axioms scaled_field_test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
