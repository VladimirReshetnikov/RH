import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTests

/-! # Gram determinants of field test columns

Each block of test columns contributes one copy of the determinant
of the basis trace form. The remaining factor is a field norm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_matMul
  blockAlgDetCoords determinant_traceForm_blockAlgMat)
open RationalDivision (rationalEq_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram traceForm blockMetric algNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h G H Y v w : PTm n}

theorem field_gram_det (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a v w h Y)
    (metric : Γ ⊢[PRAAx] matEq H (traceForm (basisTraceGram E C h) G v h) (v*h) (v*h)) :
    let T := basisTraceGram E C h
    let B := matMul (dualRows T G Y v w h) Y (w*h) (v*h) (w*h)
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram H Y (v*h) (w*h)) (w*h))
      (multiply (power (determinant T h) w) (algNorm E h (blockAlgDetCoords a B w h))) := by
  intro T B
  have rows := trace_tests star nz hg hy metric
  have gram := matEq_trans (matMul_congr_left Y (w*h) (v*h) (w*h) rows.andE₂.andE₁)
    (matMul_assoc (blockMetric T w h) _ Y (w*h) (w*h) (v*h) (w*h))
  exact rationalEq_trans (determinant_congr_matEq _ _ _ gram)
    (determinant_traceForm_blockAlgMat E a T B w h field hh
      (isBlockAlgMat_matMul star.andE₁.andE₁ rows.andE₁ hy))

#print axioms field_gram_det

end LeanProofs.IPRA.Analysis.RationalSelectedTests
