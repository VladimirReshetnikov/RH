import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRectangularAction

/-! # Scalar multiples and zero maps between coordinate actions -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalKroneckerProduct (matKron matKron_add_left matKron_scale_left)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left)
open RationalLocalInversion (scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)

variable {K L T X Y u v w h : PTm n}

open RationalDivision (rationalEq_refl)
open RationalBlockTriangular (matMul_zero_left)
open RationalMatrixTraceAndProjectors (matSub_self)

theorem respectsRect_scale (s : PTm n) (x : Γ ⊢[PRAAx] respectsRect K L X u v h) :
    Γ ⊢[PRAAx] respectsRect K L (scaleMat s X u v) u v h := by
  refine matEq_trans (scaleMat_mul_right s X L u v (v*h))
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) x) (matEq_symm ?_))
  exact matEq_trans (matMul_congr_right K u (u*h) (v*h) (matKron_scale_left s X (identityMat h) u v h h))
    (scaleMat_mul_left s K _ u (u*h) (v*h))

theorem respectsRect_zero (K L u v h : PTm n) :
    Γ ⊢[PRAAx] respectsRect K L (zeroMat u v) u v h := by
  let Z := zeroMat u v
  refine matEq_trans (matMul_zero_left u v (v*h) L) (matEq_symm ?_)
  exact matEq_trans (extend_congr K u h (matEq_symm (matSub_self Z u v)))
    (matEq_trans (extend_sub K Z Z u u v h) (matSub_self _ u (v*h)))

#print axioms respectsRect_scale
#print axioms respectsRect_zero

end LeanProofs.IPRA.Analysis.RationalSplitColumn
