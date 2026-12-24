import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Image of the correction in a simultaneous column approximation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalColumnApproximation

open_ipra
open RationalBlockTriangular (matAdd)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul matMul_congr_right)
open RationalMatrixTraceAndProjectors (matSub matSub_eq_of_add)
open RationalMatrixValuation (nat_scale_mul)
open RationalOrthogonalBasis (vecZero vecZero_matEq)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m d X V W Z Y a l R : PTm n}

theorem image_shift
    (hx : Γ ⊢[PRAAx] matEq (matMul X V m d one) (scaleMat (natCode a) Y m one) m one)
    (hw : Γ ⊢[PRAAx] matEq W
      (matAdd (scaleMat (natCode l) V d one) (scaleMat (natCode R) Z d one) d one) d one) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode R) (matMul X Z m d one) m one)
      (matSub (matMul X W m d one) (scaleMat (natCode (l*a)) Y m one) m one) m one := by
  have scaled := matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode l)) hx)
    (nat_scale_mul l a Y m one)
  refine matEq_symm (matSub_eq_of_add ?_ (matEq_symm scaled))
  refine matEq_trans (matMul_congr_right X m d one hw) ?_
  ipra_mat_expr

theorem unshift
    (hw : Γ ⊢[PRAAx] matEq W
      (matAdd (scaleMat (natCode l) V d one) (scaleMat (natCode R) Z d one) d one) d one)
    (hz : Γ ⊢[PRAAx] vecZero Z d) :
    Γ ⊢[PRAAx] matEq W (scaleMat (natCode l) V d one) d one := by
  refine matEq_trans hw ?_
  ipra_mat_expr [vecZero_matEq hz]

#print axioms image_shift
#print axioms unshift

end LeanProofs.IPRA.Analysis.RationalColumnApproximation
