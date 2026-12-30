import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDecomposition

/-! # Prescribing a matrix image subject to homogeneous constraints

For a common unknown W, the two systems C W = H and D W = 0
reduce to an image test on the restriction of C to ker D.
The solution term always satisfies the homogeneous constraints. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matSub_congr_matEq matSub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C D H W m k t r : PTm n}

def constrainedImage (C D H m k t r : PTm n) :=
  inImage (matMul C (kernel D t k) m k k) H m k r

def constrainedSolution (C D H m k t r : PTm n) :=
  let K := kernel D t k
  matMul K (coordinates (matMul C K m k k) H m k r) k k r

ipra_subst constrainedImage [subst_inImage,subst_matMul,subst_kernel]
ipra_subst constrainedSolution [subst_matMul,subst_coordinates,subst_kernel]

theorem kernel_fixes (h : Γ ⊢[PRAAx] matEq (matMul D W t k r) (zeroMat t r) t r) :
    Γ ⊢[PRAAx] matEq (matMul (kernel D t k) W k k r) W k r := by
  let L := inverse D t k
  have z := ipra_chain matEq_trans [matMul_assoc (Γ := Γ) L D W k t k r,
    matMul_congr_right L k t r h, matMul_zero_right k t r L]
  exact ipra_chain matEq_trans [matMul_sub_left _ _ W k k r,
    matSub_congr_matEq (matMul_id_left W k r) z, matSub_zero_right W k r]

theorem constrainedImage.of_solution
    (h : Γ ⊢[PRAAx] matEq H (matMul C W m k r) m r)
    (z : Γ ⊢[PRAAx] matEq (matMul D W t k r) (zeroMat t r) t r) :
    Γ ⊢[PRAAx] constrainedImage C D H m k t r := by
  apply of_factor (W := W)
  exact matEq_trans h (matEq_symm (matEq_trans (matMul_assoc C _ W m k k r)
    (matMul_congr_right C m k r (kernel_fixes z))))

theorem constrainedSolution.zero (C D H m k t r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul D (constrainedSolution C D H m k t r) t k r) (zeroMat t r) t r := by
  let Y := coordinates (matMul C (kernel D t k) m k k) H m k r
  exact ipra_chain matEq_trans [matEq_symm (matMul_assoc D (kernel D t k) Y t k k r),
    matMul_congr_left Y t k r (kernel_zero D t k), matMul_zero_left t k r Y]

theorem constrainedImage.solve (h : Γ ⊢[PRAAx] constrainedImage C D H m k t r) :
    let W := constrainedSolution C D H m k t r
    Γ ⊢[PRAAx] matEq H (matMul C W m k r) m r ⋏ matEq (matMul D W t k r) (zeroMat t r) t r :=
  .andI (matEq_trans h (matMul_assoc C (kernel D t k) _ m k k r))
    (constrainedSolution.zero C D H m k t r)

#print axioms kernel_fixes
#print axioms constrainedImage.of_solution
#print axioms constrainedSolution.zero
#print axioms constrainedImage.solve

end LeanProofs.IPRA.Analysis.RationalInnerInverse
