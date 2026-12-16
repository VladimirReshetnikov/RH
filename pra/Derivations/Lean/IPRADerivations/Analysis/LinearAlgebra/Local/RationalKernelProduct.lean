import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Determinant product from columns in a kernel

Combine the kernel columns D with the last q coordinate vectors E.
When U D = I and P D = 0, multiplication by [D,E] produces an upper
triangular block matrix with diagonal blocks I and P E. The identity
also holds for singular blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalKernelProduct

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockPartitions (interchange)
open RationalArithmetic (multiply)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat matEq_hcatMat matEq_vcatMat matMul_vcat_left
  blockLowerTri blockUpperTri determinant_blockLowerTri_id_right determinant_blockUpperTri)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_multiply_congr
  rationalEq_refl multiply_one_left rationalEq_recode)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem kernel_matrix (U P S R C p q : PTm n)
    (us : Γ ⊢[PRAAx] matEq (matMul U (vcatMat S R p q p) p (p+q) p) (identityMat p) p p)
    (pd : Γ ⊢[PRAAx] matEq (matMul P (vcatMat S R p q p) q (p+q) p) (zeroMat q p) q p)
    (pe : Γ ⊢[PRAAx] matEq (matMul P (vcatMat (zeroMat p q) (identityMat q) p q q) q (p+q) q) C q q) :
    let E := vcatMat (zeroMat p q) (identityMat q) p q q
    Γ ⊢[PRAAx] matEq (matMul (vcatMat U P p q (p+q)) (blockLowerTri S R (identityMat q) p q)
      (p+q) (p+q) (p+q)) (blockUpperTri (identityMat p) (matMul U E p (p+q) q) C p q) (p+q) (p+q) := by
  intro E
  let D := vcatMat S R p q p
  have split := interchange (Γ := Γ) S (zeroMat p q) R (identityMat q) p q p q
  refine matEq_trans (matMul_congr_right _ (p+q) (p+q) (p+q) (matEq_symm split)) ?_
  refine matEq_trans (matMul_vcat_left U P _ p q (p+q) (p+q)) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_right U D E p (p+q) p q) (matEq_hcatMat us (matEq_refl _ p q))
  exact matEq_trans (matMul_hcat_right P D E q (p+q) p q) (matEq_hcatMat pd pe)

theorem kernel_product (U P S R C p q : PTm n)
    (us : Γ ⊢[PRAAx] matEq (matMul U (vcatMat S R p q p) p (p+q) p) (identityMat p) p p)
    (pd : Γ ⊢[PRAAx] matEq (matMul P (vcatMat S R p q p) q (p+q) p) (zeroMat q p) q p)
    (pe : Γ ⊢[PRAAx] matEq (matMul P (vcatMat (zeroMat p q) (identityMat q) p q q) q (p+q) q) C q q) :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant (vcatMat U P p q (p+q)) (p+q)) (determinant S p))
      (determinant C q) := by
  have eq := determinant_congr_matEq _ _ _ (kernel_matrix U P S R C p q us pd pe)
  refine rationalEq_trans (rationalEq_symm (rationalEq_multiply_congr (rationalEq_refl _)
    (determinant_blockLowerTri_id_right S R p q))) ?_
  refine rationalEq_trans (rationalEq_symm (determinant_matMul _ _ _)) (rationalEq_trans eq ?_)
  refine rationalEq_trans (determinant_blockUpperTri _ _ _ p q)
    (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat p) (rationalEq_refl _)) ?_)
  exact rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)

#print axioms kernel_matrix
#print axioms kernel_product

end LeanProofs.IPRA.Analysis.RationalKernelProduct
