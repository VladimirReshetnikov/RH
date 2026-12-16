import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarAdjointTable
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarDualInvolution

/-! # Transpose a rectangular intertwiner using the computed dual actions -/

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

theorem table_dual (K C u h : PTm n) :
    Γ ⊢[PRAAx] dualActions (adjointTable K C u h) K C u h := by
  unfold dualActions
  ipra_enter [hj] using [subst_adjointAt,subst_stdCol,subst_adjointTable]
  exact adjointTable_pick _ _ _ hj

theorem respectsRect_transpose
    (left : Γ ⊢[PRAAx] dualActions A L C v h)
    (right : Γ ⊢[PRAAx] dualActions B K C u h)
    (x : Γ ⊢[PRAAx] respectsRect K L X u v h) :
    Γ ⊢[PRAAx] respectsRect A B (transpose X u v) v u h := by
  apply respectsRect_of_basis
  unfold respectsBasis
  ipra_enter [hj] with [x,left,right] using [subst_respectsAt,subst_stdCol,subst_transpose,
    subst_dualActions,subst_respectsRect]
  exact respectsAt_transpose (respectsRect_at (matMul (Syn.shift C) (stdCol (Syn.shift h) (var 0))
    (Syn.shift h) (Syn.shift h) one) x) (dualActions_basis left hj) (dualActions_basis right hj)

#print axioms table_dual
#print axioms respectsRect_transpose

end LeanProofs.IPRA.Analysis.RationalSplitColumn
