import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairDet

/-! # Determinant of coupled blocks

The two row factors can be singular. The supplied factorizations of
the off-diagonal blocks suffice to extract both determinants. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (vcatMat hcatMat subst_vcatMat subst_hcatMat blockDiagMat determinant_blockDiag)
open RationalBlockTriangular (matMul_blockDiag_vcat matEq_vcatMat matEq_hcatMat)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (pairBlocks pair_blocks_det)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M X Y P U V b : PTm n}

def coupled (M X Y P b : PTm n) :=
  vcatMat (hcatMat M X b b b) (hcatMat Y P b b b) b b (b+b)

ipra_subst coupled [subst_vcatMat,subst_hcatMat]

theorem factor (hx : Γ ⊢[PRAAx] matEq (matMul M U b b b) X b b)
    (hy : Γ ⊢[PRAAx] matEq (matMul P V b b b) Y b b) :
    Γ ⊢[PRAAx] matEq (coupled M X Y P b)
      (matMul (blockDiagMat M P b b) (pairBlocks U V b) (b+b) (b+b) (b+b)) (b+b) (b+b) := by
  refine matEq_symm (matEq_trans (matMul_blockDiag_vcat M P _ _ b b (b+b)) (matEq_vcatMat ?_ ?_))
  · exact matEq_trans (matMul_hcat_right M _ U b b b b) (matEq_hcatMat (matMul_id_right M b b) hx)
  exact matEq_trans (matMul_hcat_right P V _ b b b b) (matEq_hcatMat hy (matMul_id_right P b b))

theorem coupled_det (hx : Γ ⊢[PRAAx] matEq (matMul M U b b b) X b b)
    (hy : Γ ⊢[PRAAx] matEq (matMul P V b b b) Y b b) :
    Γ ⊢[PRAAx] rationalEq (determinant (coupled M X Y P b) (b+b))
      (multiply (multiply (determinant M b) (determinant P b))
        (determinant (matSub (identityMat b) (matMul V U b b b) b b) b)) :=
  rationalEq_trans (determinant_congr_matEq _ _ _ (factor hx hy))
    (rationalEq_trans (determinant_matMul _ _ (b+b))
      (rationalEq_multiply_congr (determinant_blockDiag M P b b) (pair_blocks_det U V b)))

#print axioms coupled_det

end LeanProofs.IPRA.Analysis.RationalCoupled
