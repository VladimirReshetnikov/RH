import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewPullback
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewScale

/-! # Recover skew symmetry of an integral quotient from its scaled pairing -/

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
variable {Y M : PTm n}

def weighted (D X K p r : PTm n) := matMul (transpose D p p) (matMul X K p r r) p p r

ipra_subst weighted [subst_matMul,subst_transpose]

theorem weighted_pair (X : PTm n)
    (act : Γ ⊢[PRAAx] matEq (matMul D P p p r) (matMul P K p r r) p r) :
    Γ ⊢[PRAAx] matEq (cross P (weighted D X K p r) p r)
      (cross (matMul P K p r r) (matMul X K p r r) p r) r r := by
  have tr := matEq_trans (matEq_symm (transpose_matMul D P p p r)) (transpose_congr_matEq act)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ r p p r))
    (matMul_congr_left _ r p r tr)

theorem of_weighted (hm : Γ ⊢[PRAAx] le one M) (nz : Γ ⊢[PRAAx] nonzero (determinant K r))
    (act : Γ ⊢[PRAAx] matEq (matMul D P p p r) (matMul P K p r r) p r)
    (eq : Γ ⊢[PRAAx] matEq Y (scaleMat (natCode M) (weighted D X K p r) p r) p r)
    (h : Γ ⊢[PRAAx] skew (cross P Y p r) r) :
    Γ ⊢[PRAAx] skew (cross P X p r) r := by
  refine of_pullback nz (congr (weighted_pair X act) (of_scale hm (congr ?_ h)))
  exact matEq_trans (matMul_congr_right _ r p r eq)
    (scaleMat_mul_left _ _ _ r p r)

#print axioms of_weighted

end LeanProofs.IPRA.Analysis.RationalSkew
