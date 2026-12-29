import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # Orthogonality of the projector in a scaled adjoint product

The product of T with a scalar multiple of its adjoint is self-adjoint.
If the product is I + c e, subtracting I and dividing by c recovers
the self-adjointness of e. The adjoint scale can be arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalBlockTriangular (matAdd matAdd_comm)
open RationalDivision (positive positive_nonzero)
open RationalIndependentColumns (idempotent)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left matEq_scaleMat_reciprocal)
open RationalMatrixTraceAndProjectors (matSub_eq_of_add)
open RationalPrimeValuation (nonzero)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G T S δ m c e R : PTm n}

theorem selfAdjoint_mul_scaledAdjoint
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m) :
    Γ ⊢[PRAAx] selfAdjoint G (matMul T S m m m) m := by
  have nz := symmetric_positive_nonzero G m gs gp
  refine selfAdjoint_congr_matEq ?_
    (selfAdjoint_scale (s := δ) (selfAdjoint_mul_adjoint_right G G T m m gs gs nz))
  refine matEq_trans (matEq_symm (scaleMat_mul_left δ T (rectMetricAdjoint G G T m m) m m m))
    (matMul_congr_right T m m m ?_)
  apply cancel_left nz
  unfold scaledAdjoint at adj
  ipra_mat_expr [rectMetricAdjoint_pair G G T m m nz,adj]

theorem selfAdjoint_of_shift (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] selfAdjoint G R m)
    (shift : Γ ⊢[PRAAx] matEq R (matAdd (identityMat m) (scaleMat c e m m) m m) m m) :
    Γ ⊢[PRAAx] selfAdjoint G e m := by
  have eq := matEq_scaleMat_reciprocal hc (matEq_symm
    (matSub_eq_of_add (matEq_trans shift (matAdd_comm _ _ _ _)) (matEq_refl (identityMat m) m m)))
  exact selfAdjoint_congr_matEq (matEq_symm eq)
    (selfAdjoint_scale (selfAdjoint_sub h (selfAdjoint_id G m)))

theorem orthProjector_of_shift
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (hc : Γ ⊢[PRAAx] positive c) (he : Γ ⊢[PRAAx] idempotent e m)
    (ts : Γ ⊢[PRAAx] matEq (matMul T S m m m)
      (matAdd (identityMat m) (scaleMat c e m m) m m) m m) :
    Γ ⊢[PRAAx] orthProjector G e m :=
  .andI he (selfAdjoint_of_shift (positive_nonzero hc) (selfAdjoint_mul_scaledAdjoint gs gp adj) ts)

#print axioms selfAdjoint_mul_scaledAdjoint
#print axioms selfAdjoint_of_shift
#print axioms orthProjector_of_shift

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
