import IPRADerivations.Analysis.LinearAlgebra.Local.RationalJointImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerDivisor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Composition and determinant of rectangular direct sums -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalImageIntersection

open_ipra
open PairedDiscriminants (magnitude)
open RationalBlockMatrices (determinant_blockDiag)
open RationalBlockPartitions (block_rows)
open RationalBlockTriangular (matEq_hcatMat matEq_vcatMat matMul_zero_left matMul_zero_right)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalIntegerDivisor (magnitude_product)
open RationalIntegralBlocks (integerRect integer_zero integer_hcat integer_vcat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y P Q b c m k r s : PTm n}

theorem directSum_integer (ia : Γ ⊢[PRAAx] integerRect A b m)
    (ib : Γ ⊢[PRAAx] integerRect B c k) :
    Γ ⊢[PRAAx] integerRect (directSum A B b c m k) (b+c) (m+k) :=
  integer_vcat (integer_hcat ia (integer_zero b k)) (integer_hcat (integer_zero c m) ib)

theorem directSum_product
    (x : Γ ⊢[PRAAx] matEq (matMul A X b m r) P b r)
    (y : Γ ⊢[PRAAx] matEq (matMul B Y c k s) Q c s) :
    Γ ⊢[PRAAx] matEq (matMul (directSum A B b c m k) (directSum X Y m k r s)
      (b+c) (m+k) (r+s)) (directSum P Q b c r s) (b+c) (r+s) := by
  refine matEq_trans (directSum_apply A B _ _ b c m k (r+s)) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_right _ _ _ b m r s)
      (matEq_hcatMat x (matMul_zero_right b m s A))
  exact matEq_trans (matMul_hcat_right _ _ _ c k r s)
    (matEq_hcatMat (matMul_zero_right c k r B) y)

theorem directSum_section
    (x : Γ ⊢[PRAAx] matEq (matMul A X b m b) (identityMat b) b b)
    (y : Γ ⊢[PRAAx] matEq (matMul B Y c k c) (identityMat c) c c) :
    Γ ⊢[PRAAx] matEq (matMul (directSum A B b c m k) (directSum X Y m k b c)
      (b+c) (m+k) (b+c)) (identityMat (b+c)) (b+c) (b+c) :=
  matEq_trans (directSum_product x y)
    (matEq_symm (matEq_trans (matEq_identityMat_blockDiag b c) (block_rows _ _ b c)))

theorem directSum_magnitude (ia : Γ ⊢[PRAAx] integerMatrix A b)
    (ib : Γ ⊢[PRAAx] integerMatrix B c) (ip : Γ ⊢[PRAAx] integerMatrix P (b+c))
    (eq : Γ ⊢[PRAAx] matEq P (directSum A B b c b c) (b+c) (b+c)) :
    Γ ⊢[PRAAx] magnitude (determinant P (b+c)) ≐
      magnitude (determinant A b)*magnitude (determinant B c) := by
  have diag := matEq_trans eq (matEq_symm (block_rows A B b c))
  have prod := rationalEq_trans (determinant_congr_matEq _ _ _ diag) (determinant_blockDiag A B b c)
  exact (magnitude_product ia ib (rationalEq_symm prod)
    (abs_integer _ (determinant_denominator_one _ _ ip))).eqSymm

#print axioms directSum_product
#print axioms directSum_section
#print axioms directSum_magnitude

end LeanProofs.IPRA.Analysis.RationalImageIntersection
