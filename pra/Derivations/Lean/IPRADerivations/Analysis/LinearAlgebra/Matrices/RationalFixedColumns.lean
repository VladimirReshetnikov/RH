import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralKernelProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Integral generators for columns fixed after a rational map

For any rectangular A, project its coefficients onto the kernel of
P A − A. This single integer projector works over every local ring.
The columns of A need not be independent and P need not be idempotent. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalFixedColumns

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (proj subst_proj proj_integer proj_kills proj_fixes)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left
  matSub_congr_matEq matSub_self)
open private matEq_of_matSub_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {P A s k X B l : PTm n}

def matrix (P A s k : PTm n) := proj (matSub (matMul P A s s k) A s k) s k
def columns (P A s k : PTm n) := matMul A (matrix P A s k) s k k

ipra_subst matrix [subst_proj,subst_matSub,subst_matMul]
ipra_subst columns [subst_matMul,subst_matrix]

theorem integer (P A s k : PTm n) : Γ ⊢[PRAAx] integerRect (matrix P A s k) k k :=
  proj_integer _ _ _

theorem fixed (P A s k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul P (columns P A s k) s s k) (columns P A s k) s k := by
  refine matEq_trans (matEq_symm (matMul_assoc P A (matrix P A s k) s s k k)) ?_
  exact matEq_of_matSub_zero (matEq_trans (matEq_symm (matMul_sub_left _ _ _ _ _ _))
    (proj_kills _ _ _))

theorem recover (eq : Γ ⊢[PRAAx] matEq (matMul A B s k l) X s l)
    (h : Γ ⊢[PRAAx] matEq (matMul P X s s l) X s l) :
    Γ ⊢[PRAAx] matEq (matMul (columns P A s k) B s k l) X s l := by
  have fix : Γ ⊢[PRAAx] matEq (matMul (matrix P A s k) B k k l) B k l := by
    refine proj_fixes (matEq_trans (matMul_sub_left _ _ _ _ _ _) ?_)
    have left := matEq_trans (matMul_assoc P A B s s k l)
      (matEq_trans (matMul_congr_right _ _ _ _ eq) h)
    exact matEq_trans (matSub_congr_matEq left eq) (matSub_self X s l)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _ fix) eq)

#print axioms integer
#print axioms fixed
#print axioms recover

end LeanProofs.IPRA.Analysis.RationalFixedColumns
