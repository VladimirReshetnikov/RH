import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianHadamardScalar
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftDeterminantBound
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # Absolute determinant bound from an operator norm bound

For any square rational matrix C, a bound on the energy of C in a
positive metric controls the absolute determinant. Comparing Gram
determinants avoids both eigenvectors and square roots.
-/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHadamardScalar (rational_power_product)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalLE rationalEq rationalLE_congr denominator_positive)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (determinant_gram)
open RationalDivision (positive positive_represents rationalEq_symm rationalEq_trans rationalEq_of_eq
  rationalEq_multiply_congr multiply_zero_right)
open RationalLocalInversion (scaleMat)
open RationalLocalSmith (nonzero_or_rationalEq_zero)
open RationalLoewnerAndFischer (positive_power)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMetricGraph (abs_le_of_square_le)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left rationalLE_of_rationalEq_left
  rationalLE_of_rationalEq_right sq_nonneg)
open RationalRepresentations (represents_self)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSymmetricFactorization (symmetric positivePivots)
open private same_fraction from
  IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

variable {n : ℕ} {Γ : List (Fm PTm n)} {G C x k : PTm n}

theorem determinant_metricGram (G C k : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram G C k k) k)
      (multiply (determinant G k) (multiply (determinant C k) (determinant C k))) :=
  rationalEq_trans (determinant_congr_matEq _ _ _
    (matEq_trans (matMul_congr_left C k k k (matEq_matMul_product (transpose C k k) G k))
      (matEq_matMul_product _ _ _))) (determinant_gram G C k)

theorem determinant_square_le (gs : Γ ⊢[PRAAx] symmetric G k)
    (gp : Γ ⊢[PRAAx] positivePivots G k)
    (b : Γ ⊢[PRAAx] loewnerLe (metricGram G C k k) (scaleMat (multiply x x) G k k) k) :
    let d := determinant C k
    Γ ⊢[PRAAx] rationalLE (multiply d d) (multiply (power x k) (power x k)) := by
  ipra_cases (nonzero_or_rationalEq_zero (determinant C k)) as [nz,z] with [gs,gp,b]
  · have pos := positivePivots_metricGram_of_leftInv G (ratInv C k) C k k gs gp (ratInv_mul_left C k nz)
    have h := determinant_ratio_le gs gp (metricGram_symmetric G C k k gs) pos b
      (rationalEq_symm (determinant_metricGram G C k))
    exact rationalLE_congr (.eqRefl _) (rational_power_product x x k) h.andE₂
  · have e := rationalEq_trans (rationalEq_multiply_congr z z) (rationalEq_of_eq (multiply_zero_right _))
    exact rationalLE_of_rationalEq_left (rationalEq_symm e) (sq_nonneg _)

theorem abs_determinant_le (gs : Γ ⊢[PRAAx] symmetric G k)
    (gp : Γ ⊢[PRAAx] positivePivots G k) (hx : Γ ⊢[PRAAx] positive x)
    (b : Γ ⊢[PRAAx] loewnerLe (metricGram G C k k) (scaleMat (multiply x x) G k k) k) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant C k)) (power x k) :=
  rationalLE_of_rationalEq_right (same_fraction (denominator_positive _)
    (scalar_abs_represents _ _ _ (represents_self _)) (positive_represents (positive_power x k hx)))
    (abs_le_of_square_le (determinant_square_le gs gp b))

#print axioms determinant_metricGram
#print axioms determinant_square_le
#print axioms abs_determinant_le

end LeanProofs.IPRA.Analysis.RationalLiftCompression
