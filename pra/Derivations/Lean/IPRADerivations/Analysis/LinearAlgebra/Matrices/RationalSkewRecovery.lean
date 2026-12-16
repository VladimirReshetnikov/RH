import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewCancel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewRight

/-! # Recover the adjugate equation from a weighted difference -/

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

theorem recover (hm : Γ ⊢[PRAAx] le one M) (nz : Γ ⊢[PRAAx] nonzero (determinant K r))
    (ha : Γ ⊢[PRAAx] matEq (matMul K A r r r) (matMul A K r r r) r r)
    (hp : Γ ⊢[PRAAx] matEq (matMul K P r r r) (matMul P K r r r) r r)
    (diff : Γ ⊢[PRAAx] matEq Y (scaleMat (natCode M) (weighted K X K r r) r r) r r)
    (eq : Γ ⊢[PRAAx] matEq (matMul Y (matMul A P r r r) r r r) (matMul Y K r r r) r r) :
    Γ ⊢[PRAAx] matEq (matMul (matMul X A r r r) P r r r) (matMul X K r r r) r r := by
  have step (Z : PTm n) (comm : Γ ⊢[PRAAx] matEq (matMul K Z r r r) (matMul Z K r r r) r r) :=
    matEq_trans (matMul_congr_left Z r r r diff) (weighted_right M K X r comm)
  refine matEq_trans (matMul_assoc X A P r r r r) (cancel_weighted hm nz ?_)
  exact matEq_trans (matEq_symm (step _ (commute_product ha hp)))
    (matEq_trans eq (step K (matEq_refl _ r r)))

#print axioms recover

end LeanProofs.IPRA.Analysis.RationalSkew
