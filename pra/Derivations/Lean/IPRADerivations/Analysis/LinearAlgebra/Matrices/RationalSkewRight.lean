import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewTransfer

/-! # Right multiplication through an intertwining scalar -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_left
  transpose_matSub transpose_matAdd matSub_zero_right)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P X A D K B C p r : PTm n}
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq subst_scaleMat)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalLocalInversion (scaleMat_mul_right)
open RationalDivision (rationalEq_refl)
variable {Y M U V : PTm n}

theorem weighted_right (M D X p : PTm n)
    (comm : Γ ⊢[PRAAx] matEq (matMul K U r r r) (matMul U K r r r) r r) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode M) (weighted D X K p r) p r) U p r r)
      (scaleMat (natCode M) (weighted D (matMul X U p r r) K p r) p r) p r := by
  refine matEq_trans (scaleMat_mul_right _ _ _ p r r)
    (scaleMat_congr_matEq (rationalEq_refl _) ?_)
  refine matEq_trans (matMul_assoc _ _ U p p r r) (matMul_congr_right _ p p r ?_)
  exact matEq_trans (matMul_assoc X K U p r r r) (matEq_trans (matMul_congr_right X p r r comm)
    (matEq_symm (matMul_assoc X U K p r r r)))

theorem commute_product (left : Γ ⊢[PRAAx] matEq (matMul K A r r r) (matMul A K r r r) r r)
    (right : Γ ⊢[PRAAx] matEq (matMul K P r r r) (matMul P K r r r) r r) :
    Γ ⊢[PRAAx] matEq (matMul K (matMul A P r r r) r r r)
      (matMul (matMul A P r r r) K r r r) r r := by
  refine matEq_trans (matEq_symm (matMul_assoc K A P r r r r))
    (matEq_trans (matMul_congr_left P r r r left) ?_)
  exact matEq_trans (matMul_assoc A K P r r r r) (matEq_trans (matMul_congr_right A r r r right)
    (matEq_symm (matMul_assoc A P K r r r r)))

#print axioms weighted_right
#print axioms commute_product

end LeanProofs.IPRA.Analysis.RationalSkew
