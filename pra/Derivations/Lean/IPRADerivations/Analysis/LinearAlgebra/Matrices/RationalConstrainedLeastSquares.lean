import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstrainedResidual
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageResidualEnergy

/-! # Least squares with exact homogeneous constraints

Subtract any feasible prediction before projecting the observations.
This leaves the computed residual unchanged, so its squared norm is
at most the squared error of every feasible prediction. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open RationalArgmin (rationalLE rationalLE_congr)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_zero_right matMul_sub_right)
open RationalMetricTraceInequalities (hsNormSq hsNormSq_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W t k r : PTm n}

theorem constrainedResidual_shift (C H m : PTm n)
    (z : Γ ⊢[PRAAx] matEq (matMul D W t k r) (zeroMat t r) t r) :
    Γ ⊢[PRAAx] matEq (constrainedResidual C D (matSub H (matMul C W m k r) m r) m k t r)
      (constrainedResidual C D H m k t r) m r := by
  let P := annihilator (matMul C (kernel D t k) m k k) m k
  have fit := constrainedImage.of_solution (matEq_refl (matMul C W m k r) m r) z
  have gone := constrainedImage_iff_zero.mp fit
  exact ipra_chain matEq_trans [matMul_sub_right P H (matMul C W m k r) m m r,
    matSub_congr_matEq (matEq_refl _ _ _) gone, matSub_zero_right _ _ _]

theorem constrainedResidual_least (C H m : PTm n)
    (z : Γ ⊢[PRAAx] matEq (matMul D W t k r) (zeroMat t r) t r) :
    let I := identityMat m
    let J := identityMat r
    Γ ⊢[PRAAx] rationalLE (hsNormSq I J (constrainedResidual C D H m k t r) m r)
      (hsNormSq I J (matSub H (matMul C W m k r) m r) m r) := by
  let B := matMul C (kernel D t k) m k k
  let E := matSub H (matMul C W m k r) m r
  exact rationalLE_congr (hsNormSq_congr_matEq (constrainedResidual_shift C H m z))
    (.eqRefl _) (annihilator_contracts B E m k r)

#print axioms constrainedResidual_shift
#print axioms constrainedResidual_least

end LeanProofs.IPRA.Analysis.RationalInnerInverse
