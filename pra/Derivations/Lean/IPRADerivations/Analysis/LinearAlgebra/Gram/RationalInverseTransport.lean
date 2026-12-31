import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLocalTransport

/-! # Inverses and isometries under changes of local frame -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matInv_unique)
open RationalNonzero (nonzero_of_rationalEq)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero nonzero_multiply)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transport_inverse (g G γ m : PTm n) (hg : Γ ⊢[PRAAx] nonzero (determinant g m))
    (hG : Γ ⊢[PRAAx] nonzero (determinant G m)) (hγ : Γ ⊢[PRAAx] nonzero (determinant γ m)) :
    Γ ⊢[PRAAx] matEq (transport G g (ratInv γ m) m) (ratInv (transport g G γ m) m) m m := by
  have nz : Γ ⊢[PRAAx] nonzero (determinant (transport g G γ m) m) :=
    nonzero_of_rationalEq (nonzero_multiply (frame_nonzero g γ m hg hγ) hG) (determinant_matMul _ _ _)
  refine matInv_unique _ _ _ m ?_ (ratInv_mul_right _ m nz)
  unfold transport frame
  ipra_mat_mul [ratInv_mul_right g m hg,ratInv_mul_left γ m hγ,ratInv_mul_left G m hG]

theorem transport_isometry {E a H U h g G γ : PTm n} (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (fg : Γ ⊢[PRAAx] isometry E a H U h g) (fG : Γ ⊢[PRAAx] isometry E a H U h G)
    (fγ : Γ ⊢[PRAAx] isometry E a H U h γ) :
    Γ ⊢[PRAAx] isometry E a H U h (transport g G γ (U*h)) :=
  isometry_mul alg.andE₁ (isometry_mul alg.andE₁ (isometry_inv alg fg) fγ) fG

#print axioms transport_inverse
#print axioms transport_isometry

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
