import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Recovering the full matrix of products from a pairing

If the columns of I − X C pair to zero with D, the products of the
columns of X with D determine H D by multiplication on the left by Cᵀ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalMatrixTraceAndProjectors (matEq_of_matSub_zero)

theorem pairing_retraction (H X C D b m : PTm n)
    (zero : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (matSub (identityMat b) (matMul X C b m b) b b) b b)
        H b b b) D b b m) (zeroMat b m) b m) :
    Γ ⊢[PRAAx] matEq (matMul (transpose C m b) (pairing H X D b m) b m m)
      (matMul H D b b m) b m := by
  refine matEq_symm (matEq_of_matSub_zero (matEq_trans ?_ zero))
  unfold pairing
  ipra_mat_expr

#print axioms pairing_retraction

end LeanProofs.IPRA.Analysis.RationalMetricPairing
