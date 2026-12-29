import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelPolynomialTrace

/-! # Polynomial projection onto the commutant

The tensor metric uses the inverse metric in the second factor.
With that choice the difference of left and right multiplication
by a self-adjoint A is self-adjoint, even in a nonorthogonal basis. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat)
open RationalIdentityVector (vec slide)
open RationalKroneckerProduct (matKron subst_matKron selfAdjoint_matKron symmetric_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matEq_of_matSub_zero matSub_congr_matEq matSub_self)
open RationalMatrixTranspose (transpose_transpose)
open RationalMetricTraceInequalities (selfAdjoint selfAdjoint_id selfAdjoint_sub orthProjector)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron positivePivots_ratInv)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right ratInv_symmetric)
open RationalPowerFit (residual subst_residual residual_zero residual_fixes kernel_projector)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A m : PTm n}

def tensorMetric (G m : PTm n) := matKron G (ratInv G m) m m m m

def equalizer (G A m : PTm n) := residual (tensorMetric G m) (commutator A m) (m*m)

ipra_subst tensorMetric [subst_matKron,subst_ratInv]
ipra_subst equalizer [subst_residual,subst_tensorMetric,subst_commutator,PTm.subst_mul]

theorem tensorMetric_sym (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] symmetric (tensorMetric G m) (m*m) :=
  symmetric_matKron _ _ _ _ gs (ratInv_symmetric _ _ gs (symmetric_positive_nonzero _ _ gs gp))

theorem tensorMetric_pos (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] positivePivots (tensorMetric G m) (m*m) :=
  positivePivots_matKron _ _ _ _ gs gp (ratInv_symmetric _ _ gs (symmetric_positive_nonzero _ _ gs gp))
    (positivePivots_ratInv _ _ gs gp)

theorem transpose_selfAdjoint (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint (ratInv G m) (transpose A m m) m := by
  have nz := symmetric_positive_nonzero G m gs gp
  let X := matMul (ratInv G m) (transpose A m m) m m m
  refine matEq_trans (matEq_symm (matMul_id_right X m m)) ?_
  refine matEq_trans (matMul_congr_right X m m m (matEq_symm (ratInv_mul_right G m nz))) ?_
  unfold selfAdjoint at ha
  unfold X
  ipra_mat_mul [matEq_symm ha, ratInv_mul_left G m nz, transpose_transpose A m m]

theorem commutator_selfAdjoint (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] selfAdjoint (tensorMetric G m) (commutator A m) (m*m) :=
  selfAdjoint_sub (selfAdjoint_matKron _ _ _ _ _ _ ha (selfAdjoint_id (ratInv G m) m))
    (selfAdjoint_matKron _ _ _ _ _ _ (selfAdjoint_id G m) (transpose_selfAdjoint gs gp ha))

theorem equalizer_projector (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] orthProjector (tensorMetric G m) (equalizer G A m) (m*m) :=
  kernel_projector (tensorMetric_sym gs gp) (tensorMetric_pos gs gp) (commutator_selfAdjoint gs gp ha)

theorem equalizer_agrees (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m) :
    Γ ⊢[PRAAx] agrees A (equalizer G A m) m := by
  have v := residual_zero (tensorMetric_sym gs gp) (tensorMetric_pos gs gp)
    (commutator_selfAdjoint gs gp ha)
  exact matEq_of_matSub_zero (matEq_trans (matEq_symm (matMul_sub_left _ _ _ _ _ _)) v)

theorem equalizer_identity (G A m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (equalizer G A m) (vec m) (m*m) (m*m) one) (vec m) (m*m) one := by
  have h : Γ ⊢[PRAAx] matEq (matMul (commutator A m) (vec m) (m*m) (m*m) one)
      (zeroMat (m*m) one) (m*m) one :=
    ipra_chain matEq_trans [matMul_sub_left _ _ _ _ _ _,
      matSub_congr_matEq (slide A m) (matEq_refl _ _ _), matSub_self _ _ _]
  exact residual_fixes (tensorMetric G m) h

#print axioms transpose_selfAdjoint
#print axioms commutator_selfAdjoint
#print axioms equalizer_projector
#print axioms equalizer_agrees
#print axioms equalizer_identity

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
