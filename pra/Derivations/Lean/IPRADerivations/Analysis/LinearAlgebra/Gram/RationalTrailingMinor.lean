import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur

/-! # Complementary minors from a prescribed image

Complete Y with the first p coordinate columns. The completed matrix
is block upper triangular and its image under M is block lower
triangular. This gives the identity even when M is singular. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTrailingMinor

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat vcatMat subMat)
open RationalBlockPartitions (interchange)
open RationalBlockSchur (matEq_vcat_hcat_subMat)
open RationalBlockTriangular (zeroMat matEq_hcatMat matEq_vcatMat matMul_vcat_left
  matMul_hcat_vcat matMul_zero_right matAdd_congr_matEq matAdd_zero_right
  blockLowerTri blockUpperTri determinant_blockLowerTri determinant_blockUpperTri)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr
  rationalEq_refl rationalEq_of_eq multiply_one_left rationalEq_recode)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M Y D p h : PTm n}

theorem first_columns (M p h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul M (vcatMat (identityMat p) (zeroMat h p) p h p) (p+h) (p+h) p)
      (vcatMat (subMat M zero zero p p) (subMat M p zero h p) p h p) (p+h) p := by
  have first (A B r : PTm n) :
      Γ ⊢[PRAAx] matEq (matMul (hcatMat A B r p h) (vcatMat (identityMat p) (zeroMat h p) p h p)
        r (p+h) p) A r p :=
    matEq_trans (matMul_hcat_vcat A B _ _ r p h p)
      (matEq_trans (matAdd_congr_matEq (matMul_id_right A r p) (matMul_zero_right r h p B))
        (matAdd_zero_right A r p))
  exact matEq_trans (matMul_congr_left _ (p+h) (p+h) p (matEq_vcat_hcat_subMat M p h))
    (matEq_trans (matMul_vcat_left _ _ _ p h (p+h) p) (matEq_vcatMat (first _ _ p) (first _ _ h)))

theorem completion
    (image : Γ ⊢[PRAAx] matEq (matMul M Y (p+h) (p+h) h)
      (vcatMat (zeroMat p h) D p h h) (p+h) h) :
    Γ ⊢[PRAAx] matEq (matMul M
      (blockUpperTri (identityMat p) (subMat Y zero zero p h) (subMat Y p zero h h) p h)
      (p+h) (p+h) (p+h))
      (blockLowerTri (subMat M zero zero p p) (subMat M p zero h p) D p h) (p+h) (p+h) := by
  let I := vcatMat (identityMat p) (zeroMat h p) p h p
  have split := matEq_trans (matEq_hcatMat (matEq_refl (Γ := Γ) I (p+h) p) (matEq_vcat_subMat Y p h h))
    (interchange _ _ _ _ p h p h)
  refine matEq_trans (matMul_congr_right M (p+h) (p+h) (p+h) (matEq_symm split)) ?_
  exact matEq_trans (matMul_hcat_right M I Y (p+h) (p+h) p h)
    (matEq_trans (matEq_hcatMat (first_columns M p h) image) (interchange _ _ _ _ p h p h))

theorem trailing_minor
    (image : Γ ⊢[PRAAx] matEq (matMul M Y (p+h) (p+h) h)
      (vcatMat (zeroMat p h) D p h h) (p+h) h) :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant M (p+h)) (determinant (subMat Y p zero h h) h))
      (multiply (determinant (subMat M zero zero p p) p) (determinant D h)) := by
  have det := determinant_congr_matEq _ _ _ (completion image)
  have upper := rationalEq_trans (determinant_blockUpperTri (Γ := Γ) (identityMat p)
    (subMat Y zero zero p h) (subMat Y p zero h h) p h)
    (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat p) (rationalEq_refl _))
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)))
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_symm upper))
    (rationalEq_trans (rationalEq_symm (determinant_matMul _ _ _))
      (rationalEq_trans det (determinant_blockLowerTri _ _ D p h)))

#print axioms trailing_minor

end LeanProofs.IPRA.Analysis.RationalTrailingMinor
