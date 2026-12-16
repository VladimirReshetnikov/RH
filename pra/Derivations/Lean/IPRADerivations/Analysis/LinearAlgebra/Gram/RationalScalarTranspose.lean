import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarBasisTest

/-! # Transposing a scalar equation at a specified pair of vectors -/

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

theorem respectsAt_transpose {w : PTm n}
    (ok : Γ ⊢[PRAAx] respectsAt K L X u v h z)
    (left : Γ ⊢[PRAAx] matEq (scalarAt A v h w) (transpose (scalarAt L v h z) v v) v v)
    (right : Γ ⊢[PRAAx] matEq (scalarAt B u h w) (transpose (scalarAt K u h z) u u) u u) :
    Γ ⊢[PRAAx] respectsAt A B (transpose X u v) v u h w := by
  let M := transpose X u v
  refine matEq_trans (matMul_congr_right M v u u right) (matEq_trans ?_
    (matMul_congr_left M v v u (matEq_symm left)))
  exact matEq_trans (matEq_symm (transpose_matMul _ X u u v))
    (matEq_trans (transpose_congr_matEq (matEq_symm ok)) (transpose_matMul X _ u v v))

theorem respectsRect_change
    (ok : Γ ⊢[PRAAx] respectsRect K L X u v h)
    (left : Γ ⊢[PRAAx] matEq K A u (u*h)) (right : Γ ⊢[PRAAx] matEq L B v (v*h)) :
    Γ ⊢[PRAAx] respectsRect A B X u v h :=
  matEq_trans (matMul_congr_right X u v (v*h) (matEq_symm right))
    (matEq_trans ok (matMul_congr_left _ u (u*h) (v*h) left))

#print axioms respectsAt_transpose
#print axioms respectsRect_change

end LeanProofs.IPRA.Analysis.RationalSplitColumn
