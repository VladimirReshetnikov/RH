import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiscardedTrace

/-! # The Gram operator after orthogonal projection in the target -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector selfAdjoint subst_selfAdjoint
  selfAdjoint_id rectMetricAdjoint subst_rectMetricAdjoint matrix_greedy_energy_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (selfAdjoint_mul_adjoint_left rectMetricAdjoint_mul
  hsNormSq_congr_matEq hsNormSq_left_projector_le)
open RationalMatrixTraceAndProjectors (metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities (orthProjector_complement)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)

theorem target_compression (H A s : PTm n) {G Q m : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G Q m) :
    Γ ⊢[PRAAx] matEq (gramOp G H (matMul Q A m m s) m s)
      (matMul (matMul (rectMetricAdjoint G H A m s) Q s m m) A s m s) s s := by
  let D := rectMetricAdjoint G H A m s
  have nz := symmetric_positive_nonzero G m gs gp
  have adj := matEq_trans (rectMetricAdjoint_mul G G H Q A m m s nz)
    (matMul_congr_right D s m m (metricAdjoint_eq_of_self_adjoint G Q m nz pr.andE₂))
  have idem := matEq_trans (matMul_assoc D Q Q s m m m) (matMul_congr_right D s m m pr.andE₁)
  refine matEq_trans (matMul_congr_left _ s m s adj) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ Q A s m m s)) (matMul_congr_left A s m s idem)

theorem lost_compression (H A s : PTm n) {G P Q m : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (eq : Γ ⊢[PRAAx] matEq (matSub (identityMat m) P m m) Q m m) :
    Γ ⊢[PRAAx] matEq (lostGram G H P A m s)
      (matMul (matMul (rectMetricAdjoint G H A m s) Q s m m) A s m s) s s :=
  matEq_trans (target_compression H A s gs gp (orthProjector_complement pr))
    (matMul_congr_left A s m s (matMul_congr_right _ s m m eq))

#print axioms target_compression
#print axioms lost_compression

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
