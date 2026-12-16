import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport

/-! # The source discriminant of a constrained lift

The Gram correction vanishes on the kernel. Compute the
discriminant there using the determinant of the target image.
The same calculation proves the source image invertible. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_symm rationalEq_trans rationalEq_refl rationalEq_multiply_congr)
open RationalGramFactors (disc)
open RationalKernelGram (kernel_gram)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis determinant_metricGram_right_factor)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMetricPairing (isometry_nonzero)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B R L V H b a d : PTm n}

theorem disc_square (H X b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (disc H X b b)
      (multiply (multiply (determinant X b) (determinant X b)) (determinant H b)) := by
  have gram := metricGram_congr_matEq (matEq_refl (Γ := Γ) H b b) (matEq_symm (matMul_id_left X b b))
  refine rationalEq_trans (determinant_congr_matEq _ _ b gram)
    (rationalEq_trans (determinant_metricGram_right_factor H (identityMat b) X b b) ?_)
  exact rationalEq_multiply_congr (rationalEq_refl _)
    (determinant_congr_matEq _ _ b (metricGram_id_basis H b))

theorem lift_gram (bal : Γ ⊢[PRAAx] balance H H A B R L b d a)
    (ker : Γ ⊢[PRAAx] matEq (matMul R V a d b) (zeroMat a b) a b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H b))
    (target : Γ ⊢[PRAAx] nonzero (determinant (matMul B V b d b) b)) :
    let D := determinant (matMul B V b d b) b
    let X := matMul A V b d b
    Γ ⊢[PRAAx] nonzero (determinant X b) ⋏
      rationalEq (disc H X b b) (multiply (multiply D D) (determinant H b)) := by
  intro D X
  have pair := kernel_gram (matEq_refl X b b) ker bal
  have prod := (nonzero_multiply_iff _ _).iffMpr (.andI target target)
  have whole := (nonzero_multiply_iff _ _).iffMpr (.andI prod nz)
  have eq := disc_square (Γ := Γ) H (matMul B V b d b) b
  exact .andI (isometry_nonzero (nonzero_of_rationalEq whole eq) pair)
    (rationalEq_trans (determinant_congr_matEq _ _ b pair) eq)

#print axioms disc_square
#print axioms lift_gram

end LeanProofs.IPRA.Analysis.RationalMetricGraph
