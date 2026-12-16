import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Test forms and their block coordinates

The trace metric converts a block adjoint into the ordinary test
rows. The inverse trace metric recovers the block rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_matMul isBlockAlgMat_starAdjoint)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram traceForm starAdjoint
  subst_starAdjoint blockMetric blockMetric_mul_starAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h G H Y v w : PTm n}

def dualRows (T G Y v w h : PTm n) :=
  matMul (starAdjoint T Y v w h) G (w*h) (v*h) (v*h)

ipra_subst dualRows [subst_matMul,subst_starAdjoint]

theorem trace_tests (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a v w h Y)
    (metric : Γ ⊢[PRAAx] matEq H (traceForm (basisTraceGram E C h) G v h) (v*h) (v*h)) :
    let T := basisTraceGram E C h
    let B := dualRows T G Y v w h
    let F := forms H Y (v*h) (w*h)
    Γ ⊢[PRAAx] isBlockAlgMat E a w v h B ⋏
      matEq F (matMul (blockMetric T w h) B (w*h) (w*h) (v*h)) (w*h) (v*h) ⋏
      matEq B (matMul (blockMetric (ratInv T h) w h) F (w*h) (w*h) (v*h)) (w*h) (v*h) := by
  intro T B F
  let R := transpose Y (v*h) (w*h)
  have rows := matEq_trans (matMul_assoc R (blockMetric T v h) G (w*h) (v*h) (v*h) (v*h))
    (matMul_congr_right R (w*h) (v*h) (v*h) (matEq_symm metric))
  refine .andI (isBlockAlgMat_matMul star.andE₁.andE₁ (isBlockAlgMat_starAdjoint star nz hy) hg)
    (.andI (matEq_symm ?_) ?_)
  · refine matEq_trans (matEq_symm (matMul_assoc _ _ G (w*h) (w*h) (v*h) (v*h))) ?_
    exact matEq_trans (matMul_congr_left G (w*h) (v*h) (v*h)
      (blockMetric_mul_starAdjoint T Y v w h nz)) rows
  exact matEq_trans (matMul_assoc (blockMetric (ratInv T h) w h) _ G (w*h) (w*h) (v*h) (v*h))
    (matMul_congr_right _ (w*h) (w*h) (v*h) rows)

#print axioms trace_tests

end LeanProofs.IPRA.Analysis.RationalSelectedTests
