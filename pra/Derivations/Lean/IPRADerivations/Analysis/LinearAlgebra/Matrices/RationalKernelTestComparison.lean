import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelTest

/-! # Row membership from a comparison of two column families

Apply the same weights to both families. Their difference supplies
the weights, so equality after multiplication by this one matrix
of weights already suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18200

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat transpose_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matSub_self matSub_congr_matEq)
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul transpose_transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R H b m k X Y : PTm n}

theorem inRows_of_kernelTest_left
    (z : Γ ⊢[PRAAx] matEq (matMul (transpose (kernelTest R H b m k) m k) H k m k)
      (zeroMat k k) k k) :
    Γ ⊢[PRAAx] inRows R (transpose H m k) b m k := by
  let W := kernelTest R H b m k
  have e := matEq_trans (transpose_matMul (transpose W m k) H k m k)
    (matMul_congr_right _ k m k (transpose_transpose W m k) (Γ := Γ))
  exact inRows_of_kernelTest (ipra_chain matEq_trans [matEq_symm e,
    transpose_congr_matEq z, transpose_zeroMat k k])

theorem inRows_of_kernelTest_eq
    (h : let W := kernelTest R (matSub X Y m k) b m k
      Γ ⊢[PRAAx] matEq (matMul (transpose W m k) X k m k) (matMul (transpose W m k) Y k m k) k k) :
    Γ ⊢[PRAAx] inRows R (transpose (matSub X Y m k) m k) b m k := by
  let W := kernelTest R (matSub X Y m k) b m k
  exact inRows_of_kernelTest_left (ipra_chain matEq_trans [
    matMul_sub_right (transpose W m k) X Y k m k, matSub_congr_matEq h (matEq_refl _ _ _),
    matSub_self _ k k])

#print axioms inRows_of_kernelTest_left
#print axioms inRows_of_kernelTest_eq

end LeanProofs.IPRA.Analysis.RationalInnerInverse
