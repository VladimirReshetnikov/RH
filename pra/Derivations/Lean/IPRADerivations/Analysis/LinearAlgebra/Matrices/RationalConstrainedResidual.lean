import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstrainedImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageAnnihilator

/-! # Residual of the solution with homogeneous constraints

The same operator tests exact feasibility and measures the error of
the computed column when the prescribed data lie outside the image. -/

set_option autoImplicit false
set_option maxHeartbeats 853000
set_option maxRecDepth 17900

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C D H m k t r : PTm n}

def constrainedResidual (C D H m k t r : PTm n) :=
  let B := matMul C (kernel D t k) m k k
  matMul (annihilator B m k) H m m r

ipra_subst constrainedResidual [annihilator,subst_matSub,subst_matMul,subst_identityMat,
  subst_inverse,subst_kernel]

theorem constrainedResidual_eq (C D H m k t r : PTm n) :
    let W := constrainedSolution C D H m k t r
    Γ ⊢[PRAAx] matEq (constrainedResidual C D H m k t r) (matSub H (matMul C W m k r) m r) m r := by
  let K := kernel D t k
  let B := matMul C K m k k
  exact matEq_trans (annihilator_apply B H m k r)
    (matSub_congr_matEq (matEq_refl H m r) (matMul_assoc C K (coordinates B H m k r) m k k r))

theorem constrainedImage_iff_zero :
    (Γ ⊢[PRAAx] constrainedImage C D H m k t r) ↔
    (Γ ⊢[PRAAx] matEq (constrainedResidual C D H m k t r) (zeroMat m r) m r) :=
  image_iff_annihilator (B := matMul C (kernel D t k) m k k) (A := H)

#print axioms constrainedResidual_eq
#print axioms constrainedImage_iff_zero

end LeanProofs.IPRA.Analysis.RationalInnerInverse
