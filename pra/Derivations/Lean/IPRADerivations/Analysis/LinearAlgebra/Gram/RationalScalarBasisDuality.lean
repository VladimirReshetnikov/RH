import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarActionLinear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarTranspose

/-! # Extending an adjoint identity from individual scalar vectors -/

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

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
variable {C A B T : PTm n}

open RationalBlockTriangular (matMul_zero_right transpose_zeroMat matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (transpose_matAdd transpose_scaleMat)
open RationalDivision (rationalEq_refl)

def adjointAt (L K C u h z : PTm n) :=
  matEq (scalarAt L u h z) (transpose (scalarAt K u h (matMul C z h h one)) u u) u u

ipra_subst adjointAt [subst_matEq,subst_scalarAt,subst_transpose,subst_matMul]

theorem adjointAt_congr {w : PTm n} (e : Γ ⊢[PRAAx] matEq z w h one)
    (ok : Γ ⊢[PRAAx] adjointAt L K C u h z) :
    Γ ⊢[PRAAx] adjointAt L K C u h w :=
  matEq_trans (matEq_symm (scalarAt_congr L u e)) (matEq_trans ok
    (transpose_congr_matEq (scalarAt_congr K u (matMul_congr_right C h h one e))))

theorem adjointAt_zero (L K C u h : PTm n) :
    Γ ⊢[PRAAx] adjointAt L K C u h (zeroMat h one) :=
  matEq_trans (scalarAt_zero L u h) (matEq_symm (matEq_trans
    (transpose_congr_matEq (matEq_trans (scalarAt_congr K u (matMul_zero_right h h one C))
      (scalarAt_zero K u h))) (transpose_zeroMat u u)))

theorem adjointAt_add {w : PTm n}
    (a : Γ ⊢[PRAAx] adjointAt L K C u h z) (b : Γ ⊢[PRAAx] adjointAt L K C u h w) :
    Γ ⊢[PRAAx] adjointAt L K C u h (matAdd z w h one) := by
  refine matEq_trans (scalarAt_add L u h z w) (matEq_trans (matAdd_congr_matEq a b) (matEq_symm ?_))
  exact matEq_trans (transpose_congr_matEq (matEq_trans
    (scalarAt_congr K u (matMul_add_right C z w h h one)) (scalarAt_add K u h _ _)))
    (transpose_matAdd _ _ u u)

theorem adjointAt_scale (c : PTm n) (a : Γ ⊢[PRAAx] adjointAt L K C u h z) :
    Γ ⊢[PRAAx] adjointAt L K C u h (scaleMat c z h one) := by
  refine matEq_trans (scalarAt_scale L u h c z)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl c) a) (matEq_symm ?_))
  exact matEq_trans (transpose_congr_matEq (matEq_trans
    (scalarAt_congr K u (scaleMat_mul_left c C z h h one)) (scalarAt_scale K u h c _)))
    (transpose_scaleMat c _ u u)

#print axioms adjointAt_zero
#print axioms adjointAt_add
#print axioms adjointAt_scale

end LeanProofs.IPRA.Analysis.RationalSplitColumn
