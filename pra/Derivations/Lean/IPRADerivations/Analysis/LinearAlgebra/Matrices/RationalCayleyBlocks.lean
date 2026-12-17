import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyFactor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraLiftExchange

/-! # Linearity of the Cayley extension over a rational star algebra -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockAlgebraLiftExchange (isBlockAlgMat_rectMetricAdjoint_traceForm)
open RationalMatrixTraceAndProjectors (metricAdjoint)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C G M N u h : PTm n}

theorem transform_linear (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (left : Γ ⊢[PRAAx] isBlockAlgMat E a u u h M)
    (right : Γ ⊢[PRAAx] isBlockAlgMat E a u u h N) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u u h (transform M N (u*h)) := by
  have unit := isBlockAlgMat_id E a u h alg
  exact isBlockAlgMat_matMul alg (isBlockAlgMat_add unit (isBlockAlgMat_sub left right))
    (isBlockAlgMat_matMul alg (isBlockAlgMat_add unit left) (isBlockAlgMat_sub unit right))

theorem shear_linear (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (trace : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (form : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h)))
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a u u h M) :
    let H := traceForm (basisTraceGram E C h) G u h
    Γ ⊢[PRAAx] isBlockAlgMat E a u u h (shear H M (u*h)) := by
  intro H
  have scaled : Γ ⊢[PRAAx] isBlockAlgMat E a u u h (half M (u*h)) := isBlockAlgMat_scale _ lin
  have adj : Γ ⊢[PRAAx] isBlockAlgMat E a u u h (metricAdjoint H (half M (u*h)) (u*h)) :=
    isBlockAlgMat_rectMetricAdjoint_traceForm E a C G G _ u u h star trace form form nz scaled
  exact transform_linear star.andE₁.andE₁ scaled adj

#print axioms transform_linear
#print axioms shear_linear

end LeanProofs.IPRA.Analysis.RationalCayley
