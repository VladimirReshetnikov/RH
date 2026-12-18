import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer

/-! # Determinant bounds for a positive comparison pairing

Loewner comparison with a multiple of the Gram matrix bounds the
determinant ratio directly. The compression need not be symmetric in
the chosen coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (positive positive_nonzero rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalLoewnerAndFischer (loewnerLe_determinant_le positive_determinant_of_positivePivots
  positive_right_of_mul_pos rationalLE_cancel_pos_left)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (positive_of_rationalEq)
open RationalPositiveDefiniteEquivalence (loewnerLe symmetric_scaleMat)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G c x H V U m k : PTm n}

theorem determinant_ratio_le (gs : Γ ⊢[PRAAx] symmetric G k)
    (gp : Γ ⊢[PRAAx] positivePivots G k)
    (sa : Γ ⊢[PRAAx] symmetric A k) (pa : Γ ⊢[PRAAx] positivePivots A k)
    (bound : Γ ⊢[PRAAx] loewnerLe A (scaleMat x G k k) k)
    (eq : Γ ⊢[PRAAx] rationalEq (multiply (determinant G k) c) (determinant A k)) :
    Γ ⊢[PRAAx] positive c ⋏ rationalLE c (power x k) := by
  have dg := positive_determinant_of_positivePivots G k gs gp
  have da := positive_determinant_of_positivePivots A k sa pa
  have h := loewnerLe_determinant_le _ _ _ sa (symmetric_scaleMat _ _ _ gs) pa bound
  exact .andI (positive_right_of_mul_pos (positive_of_rationalEq da (rationalEq_symm eq)) dg)
    (rationalLE_cancel_pos_left dg (rationalLE_of_rationalEq (rationalEq_symm eq)
      (rationalEq_trans (determinant_scaleMat _ _ _) (rationalEq_of_eq (multiply_commutative _ _))) h))

theorem determinant_le_of_pairing
    (gs : Γ ⊢[PRAAx] symmetric (metricGram H V m k) k)
    (gp : Γ ⊢[PRAAx] positivePivots (metricGram H V m k) k)
    (ps : Γ ⊢[PRAAx] symmetric (pairing H V U m k) k)
    (pp : Γ ⊢[PRAAx] positivePivots (pairing H V U m k) k)
    (bound : Γ ⊢[PRAAx] loewnerLe (pairing H V U m k) (scaleMat x (metricGram H V m k) k k) k) :
    let d := determinant (compressed H V U m k) k
    Γ ⊢[PRAAx] positive d ⋏ rationalLE d (power x k) :=
  determinant_ratio_le gs gp ps pp bound
    (determinant_compressed U (positive_nonzero (positive_determinant_of_positivePivots _ _ gs gp)))

#print axioms determinant_ratio_le
#print axioms determinant_le_of_pairing

end LeanProofs.IPRA.Analysis.RationalLiftCompression
