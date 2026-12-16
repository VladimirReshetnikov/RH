import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalSplit

/-! # Joining paired column families in opposite orders

For a symmetric form, the pairings Xᵀ H Y and Yᵀ H X are transposes.
If Xᵀ H X vanishes, the determinant of the opposite-order pairing is
the square of their common determinant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPairedBlocks

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (determinant_transpose matEq_blockDiagMat transpose_identityMat zeroMat)
open RationalBorderPairing (determinant_border)
open RationalDivision (rationalEq_multiply_congr rationalEq_refl rationalEq_trans)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalOrthogonalSplit (gram_split_symm)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose symmetric_of_matEq_transpose)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_swap (H X Y b p : PTm n) (sh : Γ ⊢[PRAAx] symmetric H b) :
    Γ ⊢[PRAAx] matEq (pairing H Y X b p) (transpose (pairing H X Y b p) p p) p p := by
  have adj := matEq_trans (transpose_matMul (Γ := Γ) (transpose X b p) H p b b)
    (matEq_trans (matMul_congr_left _ b b p (symmetric_to_matEq_transpose sh))
      (matMul_congr_right H b b p (transpose_transpose X b p)))
  exact matEq_trans (matMul_assoc _ H X p b b p)
    (matEq_symm (matEq_trans (transpose_matMul _ Y p b p) (matMul_congr_right _ p b p adj)))

theorem opposite (H X Y b p : PTm n) (sh : Γ ⊢[PRAAx] symmetric H b)
    (hx : Γ ⊢[PRAAx] matEq (metricGram H X b p) (zeroMat p p) p p) :
    Γ ⊢[PRAAx] rationalEq
      (determinant (pairing H (hcatMat X Y b p p) (hcatMat Y X b p p) b (p+p)) (p+p))
      (multiply (determinant (pairing H X Y b p) p) (determinant (pairing H X Y b p) p)) := by
  have flip := determinant_congr_matEq _ _ p (pairing_swap H X Y b p sh)
  exact rationalEq_trans (determinant_border H X Y Y X b p p hx)
    (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_trans flip (determinant_transpose _ p)))

private theorem identity_pair (X Y b p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b p) (identityMat b) p b b) Y p b q)
      (matMul (transpose X b p) Y p b q) p q :=
  matMul_congr_left Y p b q (matMul_id_right _ p b)

theorem orthonormal_join (X Y b p q : PTm n)
    (xx : Γ ⊢[PRAAx] matEq (matMul (transpose X b p) X p b p) (identityMat p) p p)
    (yy : Γ ⊢[PRAAx] matEq (matMul (transpose Y b q) Y q b q) (identityMat q) q q)
    (xy : Γ ⊢[PRAAx] matEq (matMul (transpose X b p) Y p b q) (zeroMat p q) p q) :
    Γ ⊢[PRAAx] matEq
      (matMul (transpose (hcatMat X Y b p q) b (p+q)) (hcatMat X Y b p q) (p+q) b (p+q))
      (identityMat (p+q)) (p+q) (p+q) := by
  let Z := hcatMat X Y b p q
  have split := gram_split_symm (identityMat b) X Y b p q
    (symmetric_of_matEq_transpose (transpose_identityMat b)) (matEq_trans (identity_pair X Y b p q) xy)
  have diag := matEq_blockDiagMat (matEq_trans (identity_pair X X b p p) xx)
    (matEq_trans (identity_pair Y Y b q q) yy)
  exact matEq_trans (matEq_symm (identity_pair Z Z b (p+q) (p+q)))
    (matEq_trans split (matEq_trans diag (matEq_symm (matEq_identityMat_blockDiag p q))))

#print axioms opposite
#print axioms orthonormal_join

end LeanProofs.IPRA.Analysis.RationalPairedBlocks
