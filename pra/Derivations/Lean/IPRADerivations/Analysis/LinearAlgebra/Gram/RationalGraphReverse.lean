import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStackedKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphFrames
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport

/-! # A lift of the target also gives a lift of the source

Swap the coordinate systems and evaluate the balance identity on
the chosen section. The source image is an isometry, so its inverse
normalizes the same columns for the original graph. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (blockDiagMat)
open RationalBlockRank (stack_zero)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J C G p h r d X : PTm n}

theorem reverse_lift (x z : Coordinates n)
    (base : Γ ⊢[PRAAx] x.split x J C G p h d r)
    (other : Γ ⊢[PRAAx] z.split z J C G p h d r)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat J C p h) (p+h)))
    (target : Γ ⊢[PRAAx] matEq (matMul (z.exchangeWith x p h d) X (p+h) d (p+h))
      (identityMat (p+h)) (p+h) (p+h))
    (left : Γ ⊢[PRAAx] matEq (matMul x.constraint X r d (p+h)) (zeroMat r (p+h)) r (p+h))
    (right : Γ ⊢[PRAAx] matEq (matMul z.constraint X r d (p+h)) (zeroMat r (p+h)) r (p+h)) :
    let b := p+h
    let F := matMul (x.exchangeWith z p h d) X b d b
    Γ ⊢[PRAAx] matEq (matMul (ratInv F b) F b b b) (identityMat b) b b ⋏
      matEq (matMul (x.system z r r d) X (r+r) d b) (zeroMat (r+r) b) (r+r) b := by
  intro b F
  have bal := z.balanced x other base
  have ker := stack_zero right left
  have iso := isometry (graph_rows bal target ker) target ker
  exact .andI (ratInv_mul_left F b (isometry_nonzero nz iso)) (stack_zero left right)

#print axioms reverse_lift

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
