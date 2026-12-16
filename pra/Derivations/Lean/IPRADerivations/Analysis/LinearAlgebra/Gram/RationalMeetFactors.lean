import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Factoring a row congruence through an integral triangular matrix

The second block of rows is congruent to K times the first modulo B.
The resulting left factor has the same absolute determinant as B,
including when B is singular. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMeetFactors

open_ipra
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (top)
open RationalBlockTriangular (blockLowerTri determinant_blockLowerTri matAdd matMul_vcat_left
  matMul_hcat_vcat matEq_vcatMat)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_multiply_congr
  rationalEq_refl multiply_one_left rationalEq_recode)
open RationalIntegralBlocks (integerRect integer_stack integer_hcat integer_identity integer_zero)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y K B Z r s p : PTm n}

theorem rows
    (eq : Γ ⊢[PRAAx] matEq Y (matAdd (matMul K X s r p) (matMul B Z s s p) s p) s p) :
    Γ ⊢[PRAAx] matEq (vcatMat X Y r s p)
      (matMul (blockLowerTri (identityMat r) K B r s) (vcatMat X Z r s p) (r+s) (r+s) p)
      (r+s) p :=
  matEq_symm (matEq_trans (matMul_vcat_left _ _ _ r s (r+s) p)
    (matEq_vcatMat (top X Z r s p)
      (matEq_trans (matMul_hcat_vcat K B X Z s r s p) (matEq_symm eq))))

theorem magnitude_eq {U : PTm n} (iu : Γ ⊢[PRAAx] integerMatrix U p)
    (ib : Γ ⊢[PRAAx] integerMatrix B s)
    (eq : Γ ⊢[PRAAx] rationalEq (determinant U p) (determinant B s)) :
    Γ ⊢[PRAAx] magnitude (determinant U p) ≐ magnitude (determinant B s) := by
  have u := abs_integer _ (determinant_denominator_one U p iu)
  have b := abs_integer _ (determinant_denominator_one B s ib)
  exact natCode_inj (rationalEq_trans (rationalEq_symm u) (rationalEq_trans (abs_congr eq) b))

theorem factor (ix : Γ ⊢[PRAAx] integerRect X r (r+s))
    (ik : Γ ⊢[PRAAx] integerRect K s r) (ib : Γ ⊢[PRAAx] integerMatrix B s)
    (iz : Γ ⊢[PRAAx] integerRect Z s (r+s))
    (eq : Γ ⊢[PRAAx] matEq Y
      (matAdd (matMul K X s r (r+s)) (matMul B Z s s (r+s)) s (r+s)) s (r+s)) :
    let U := blockLowerTri (identityMat r) K B r s
    let V := vcatMat X Z r s (r+s)
    Γ ⊢[PRAAx] integerMatrix U (r+s) ⋏ integerMatrix V (r+s) ⋏
      matEq (vcatMat X Y r s (r+s)) (matMul U V (r+s) (r+s) (r+s)) (r+s) (r+s) ⋏
      magnitude (determinant U (r+s)) ≐ magnitude (determinant B s) := by
  intro U V
  have iu : Γ ⊢[PRAAx] integerMatrix U (r+s) :=
    integer_stack _ _ r s (integer_hcat (integer_identity r) (integer_zero r s)) (integer_hcat ik ib)
  refine .andI iu (.andI (integer_stack X Z r s ix iz) (.andI (rows eq) (magnitude_eq iu ib ?_)))
  refine rationalEq_trans (determinant_blockLowerTri _ _ _ r s)
    (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat r) (rationalEq_refl _)) ?_)
  exact rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)

#print axioms rows
#print axioms magnitude_eq
#print axioms factor

end LeanProofs.IPRA.Analysis.RationalMeetFactors
