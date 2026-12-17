import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerInverse

/-! # From a product kernel to orthogonality

A row weight can be singular. Only the forward implication from
vanishing products to vanishing pairings is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (zeroMat matNeg matMul_zero_right)
open RationalBorderMetric (pairRows)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMetricPairing (matEq_of_matSub_zero nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G D B F V N r h d w m : PTm n}

namespace RationalInnerInverse

theorem nonzero_of_kernel_zero (nil : Γ ⊢[PRAAx] matEq (kernel A w w) (zeroMat w w) w w) :
    Γ ⊢[PRAAx] nonzero (determinant A w) :=
  nonzero_det_of_left_inverse (inverse A w w) A w (matEq_symm (matEq_of_matSub_zero nil))

#print axioms nonzero_of_kernel_zero

end RationalInnerInverse

namespace RationalMetricGraph.Coordinates

theorem product_perp (x : Coordinates n)
    (row : Γ ⊢[PRAAx] matEq (matMul D (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows G F d (r+h)) (r+h) d)
    (ker : Γ ⊢[PRAAx] matEq (matMul (x.products B N h r d) V (r+h) (r+h) m)
      (zeroMat (r+h) m) (r+h) m) :
    Γ ⊢[PRAAx] matEq (matMul (pairRows G F d (r+h)) (matMul B V d (r+h) m) (r+h) d m)
      (zeroMat (r+h) m) (r+h) m := by
  let q := r+h
  let M := x.products B N h r d
  have prod := matEq_trans (x.product_pairing B row) (matEq_symm (matMul_neg_left D M q q q))
  exact matEq_trans (matEq_symm (matMul_assoc (pairRows G F d q) B V q d q m))
    (matEq_trans (matMul_congr_left V q q m prod)
      (matEq_trans (matMul_assoc (matNeg D q q) M V q q q m)
        (matEq_trans (matMul_congr_right _ q q m ker) (matMul_zero_right _ _ _ _))))

#print axioms product_perp

end RationalMetricGraph.Coordinates
end LeanProofs.IPRA.Analysis
