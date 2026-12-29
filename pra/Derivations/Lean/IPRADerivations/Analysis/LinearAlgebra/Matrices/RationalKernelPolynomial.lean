import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerResidual
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerFitKernel

/-! # A polynomial projector onto the kernel of a self-adjoint operator

Subtract from the identity its fit to a bounded list of positive
powers. The trace calculation forces the image into the kernel.
Every positive power kills that kernel, so the residual fixes it.
No eigenvalues are required. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalPowerFit

open_ipra
open RationalArgmin (rationalLE_congr reflexive)
open RationalBlockTriangular (zeroMat)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matTrace matTrace_congr_matEq matMul_sub_left
  matSub_congr_matEq matSub_zero_right)
open RationalMetricTraceInequalities (hsNormSq hsInner orthProjector rectMetricAdjoint_eq_of_pair
  rectMetricAdjoint_mul selfAdjoint zero_of_metric_norm)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A m E V r : PTm n}

theorem product_norm (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m) (he : Γ ⊢[PRAAx] selfAdjoint G E m) :
    Γ ⊢[PRAAx] hsNormSq G G (matMul A E m m m) m m ≐
      matTrace (matMul (matMul E (matMul A A m m m) m m m) E m m m) m := by
  have nz := symmetric_positive_nonzero G m gs gp
  have a := rectMetricAdjoint_eq_of_pair (A := A) (U := A) nz ha
  have e := rectMetricAdjoint_eq_of_pair (A := E) (U := E) nz he
  unfold hsNormSq hsInner
  apply matTrace_congr_matEq
  ipra_mat_mul [rectMetricAdjoint_mul G G G A E m m m nz, a, e]

theorem residual_zero (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] matEq (matMul A (residual G A m) m m m) (zeroMat m m) m m := by
  have z := (product_norm gs gp ha (residual_selfAdjoint ha)).eqTrans (squareTest_residual gs gp ha)
  exact zero_of_metric_norm gs gp gs gp (rationalLE_congr z.eqSymm (.eqRefl _) (reflexive _))

theorem residual_fixes (G : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A V m m r) (zeroMat m r) m r) :
    Γ ⊢[PRAAx] matEq (matMul (residual G A m) V m m r) V m r := by
  have z := positive_fit_kills G (identityMat m) (length A m) h
  exact ipra_chain matEq_trans [matMul_sub_left _ _ _ _ _ _,
    matSub_congr_matEq (matMul_id_left _ _ _) z, matSub_zero_right _ _ _]

theorem kernel_projector (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] orthProjector G (residual G A m) m :=
  .andI (residual_fixes G (residual_zero gs gp ha)) (residual_selfAdjoint ha)

#print axioms product_norm
#print axioms residual_zero
#print axioms residual_fixes
#print axioms kernel_projector

end LeanProofs.IPRA.Analysis.RationalPowerFit
