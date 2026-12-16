import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Removing a common invertible right factor from a scaled difference -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_difference {A B Z Y m r M : PTm n}
    (nz : Γ ⊢[PRAAx] nonzero (determinant Y r))
    (eq : Γ ⊢[PRAAx] matEq (matSub A B m r) (scaleMat (natCode M) (matMul Z Y m r r) m r) m r) :
    Γ ⊢[PRAAx] matEq (matSub (matMul A (ratInv Y r) m r r) (matMul B (ratInv Y r) m r r) m r)
      (scaleMat (natCode M) Z m r) m r := by
  let U := ratInv Y r
  refine matEq_trans (matEq_symm (matMul_sub_left A B U m r r)) ?_
  refine matEq_trans (matMul_congr_left U m r r eq) ?_
  refine matEq_trans (scaleMat_mul_right _ _ _ m r r) (scaleMat_congr_matEq (rationalEq_refl _) ?_)
  exact matEq_trans (matMul_assoc Z Y U m r r r)
    (matEq_trans (matMul_congr_right Z m r r (ratInv_mul_right Y r nz)) (matMul_id_right Z m r))

#print axioms inverse_difference

end LeanProofs.IPRA.Analysis.RationalSplitColumn
