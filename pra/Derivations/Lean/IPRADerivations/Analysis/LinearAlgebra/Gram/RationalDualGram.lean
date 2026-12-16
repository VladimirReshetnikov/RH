import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualTests

/-! # The Gram determinant of dual test columns

The determinant of the block trace metric clears the dual basis
change and leaves the norm of the determinant over the field. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_matMul
  blockAlgDetCoords determinant_eq_algNorm_blockAlgDet)
open RationalBlockTriangular (determinant_transpose)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram traceForm blockMetric
  determinant_blockMetric algNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h G H Y v w : PTm n}

theorem dual_gram_det (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a v w h Y)
    (metric : Γ ⊢[PRAAx] matEq H (traceForm (basisTraceGram E C h) G v h) (v*h) (v*h)) :
    let T := basisTraceGram E C h
    let Z := dualTests Y T v w h
    let B := matMul (dualRows T G Y v w h) Y (w*h) (v*h) (w*h)
    Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (metricGram H Z (v*h) (w*h)) (w*h)) (power (determinant T h) w))
      (algNorm E h (blockAlgDetCoords a B w h)) := by
  intro T Z B
  have rows := dual_forms star nz hg hy metric
  have factor := rationalEq_trans (determinant_transpose (Γ := Γ) (blockMetric T w h) (w*h))
    (determinant_blockMetric T w h)
  have prod := rationalEq_trans (determinant_matMul (Γ := Γ) (metricGram H Z (v*h) (w*h)) _ (w*h))
    (rationalEq_multiply_congr (rationalEq_refl _) factor)
  refine rationalEq_trans (rationalEq_symm prod)
    (rationalEq_trans (determinant_congr_matEq _ _ _ rows.andE₂.andE₂) ?_)
  exact determinant_eq_algNorm_blockAlgDet E a B w h field hh
    (isBlockAlgMat_matMul star.andE₁.andE₁ rows.andE₁ hy)

#print axioms dual_gram_det

end LeanProofs.IPRA.Analysis.RationalSelectedTests
