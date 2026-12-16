import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewTransfer

/-! # Cancelling a scaled pairing with nonsingular outer factors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (determinant_transpose)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D K X Y M p r : PTm n}

theorem cancel_weighted_rect (hm : Γ ⊢[PRAAx] le one M)
    (nd : Γ ⊢[PRAAx] nonzero (determinant D p)) (nk : Γ ⊢[PRAAx] nonzero (determinant K r))
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) (weighted D X K p r) p r)
      (scaleMat (natCode M) (weighted D Y K p r) p r) p r) :
    Γ ⊢[PRAAx] matEq X Y p r := by
  have right := cancel_left (nonzero_of_rationalEq nd (determinant_transpose D p)) (cancel_scale hm eq)
  have undo (Z : PTm n) := matEq_trans (matMul_assoc Z K (ratInv K r) p r r r)
    (matEq_trans (matMul_congr_right Z p r r (ratInv_mul_right K r nk)) (matMul_id_right Z p r))
  exact matEq_trans (matEq_symm (undo X))
    (matEq_trans (matMul_congr_left _ p r r right) (undo Y))

theorem cancel_weighted (hm : Γ ⊢[PRAAx] le one M) (nz : Γ ⊢[PRAAx] nonzero (determinant K r))
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) (weighted K X K r r) r r)
      (scaleMat (natCode M) (weighted K Y K r r) r r) r r) :
    Γ ⊢[PRAAx] matEq X Y r r :=
  cancel_weighted_rect hm nz nz eq

#print axioms cancel_weighted

end LeanProofs.IPRA.Analysis.RationalSkew
