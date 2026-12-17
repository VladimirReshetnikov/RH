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
open RationalBorderMetric (pairRows cross)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing matEq_of_matSub_zero nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G D B F V N r h d w m : PTm n}

namespace RationalInnerInverse

theorem nonzero_of_kernel_zero (nil : Γ ⊢[PRAAx] matEq (kernel A w w) (zeroMat w w) w w) :
    Γ ⊢[PRAAx] nonzero (determinant A w) :=
  nonzero_det_of_left_inverse (inverse A w w) A w (matEq_symm (matEq_of_matSub_zero nil))

#print axioms nonzero_of_kernel_zero

end RationalInnerInverse

namespace RationalBorderedColumns

variable {j M : PTm n}

theorem weighted_perp
    (eq : Γ ⊢[PRAAx] matEq (pairing G F B d j) (matNeg (matMul A M j j j) j j) j j)
    (ker : Γ ⊢[PRAAx] matEq (matMul M V j j m) (zeroMat j m) j m) :
    Γ ⊢[PRAAx] matEq (cross G F (matMul B V d j m) d j m) (zeroMat j m) j m := by
  have prod := matEq_trans eq (matEq_symm (matMul_neg_left A M j j j))
  exact matEq_trans (matEq_symm (matMul_assoc (pairRows G F d j) B V j d j m))
    (matEq_trans (matMul_congr_left V j j m prod)
      (matEq_trans (matMul_assoc (matNeg A j j) M V j j j m)
        (matEq_trans (matMul_congr_right _ j j m ker) (matMul_zero_right _ _ _ _))))

#print axioms weighted_perp

end RationalBorderedColumns

namespace RationalMetricGraph.Coordinates

theorem product_perp (x : Coordinates n)
    (row : Γ ⊢[PRAAx] matEq (matMul D (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows G F d (r+h)) (r+h) d)
    (ker : Γ ⊢[PRAAx] matEq (matMul (x.products B N h r d) V (r+h) (r+h) m)
      (zeroMat (r+h) m) (r+h) m) :
    Γ ⊢[PRAAx] matEq (matMul (pairRows G F d (r+h)) (matMul B V d (r+h) m) (r+h) d m)
      (zeroMat (r+h) m) (r+h) m :=
  RationalBorderedColumns.weighted_perp (x.product_pairing B row) ker

#print axioms product_perp

end RationalMetricGraph.Coordinates
end LeanProofs.IPRA.Analysis
