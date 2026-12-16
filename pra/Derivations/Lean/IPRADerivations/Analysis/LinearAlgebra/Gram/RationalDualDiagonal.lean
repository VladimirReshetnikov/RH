import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBlockDiagonalCap

/-! # Gram matrix of dual trace tests

Symmetry of the basis trace form identifies the transposed inverse
metric with the inverse metric itself. Thus each diagonal block of
the field pairing controls the corresponding dual test lengths. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (transpose_identityMat)
open RationalBorderScale (border)
open RationalDeterminantOrder (diagLe)
open RationalKroneckerProduct (transpose_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv ratInv_symmetric symmetric_to_matEq_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram basisTraceGram_symmetric traceForm blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h G H Y v w : PTm n}

theorem dual_metric (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a v w h Y)
    (metric : Γ ⊢[PRAAx] matEq H (traceForm (basisTraceGram E C h) G v h) (v*h) (v*h)) :
    let T := basisTraceGram E C h
    let Z := dualTests Y T v w h
    let B := dualRows T G Y v w h
    let J := matMul B Y (w*h) (v*h) (w*h)
    Γ ⊢[PRAAx] matEq (metricGram H Z (v*h) (w*h))
      (matMul J (blockMetric (ratInv T h) w h) (w*h) (w*h) (w*h)) (w*h) (w*h) := by
  intro T Z B J
  let m := w*h
  let D := blockMetric (ratInv T h) w h
  have sym := ratInv_symmetric T h (basisTraceGram_symmetric E a C h star) nz
  have tr := matEq_trans (transpose_matKron (Γ := Γ) (identityMat w) (ratInv T h) w w h h)
    (matKron_congr_matEq (transpose_identityMat w) (symmetric_to_matEq_transpose sym))
  have rows := (dual_forms star nz hg hy metric).andE₂.andE₁
  refine matEq_trans (matMul_congr_left Z m (v*h) m rows) ?_
  exact matEq_trans (matEq_symm (matMul_assoc B Y (transpose D m m) m (v*h) m m))
    (matMul_congr_right J m m m tr)

theorem dual_diagonal {N : PTm n} (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a v w h Y)
    (metric : Γ ⊢[PRAAx] matEq H (traceForm (basisTraceGram E C h) G v h) (v*h) (v*h))
    (hh : Γ ⊢[PRAAx] le one h)
    (diag : Γ ⊢[PRAAx] blockDiagonal
      (matMul (dualRows (basisTraceGram E C h) G Y v w h) Y (w*h) (v*h) (w*h)) w h N)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (basisTraceGram E C h) h) (identityMat h) h) :
    let Z := dualTests Y (basisTraceGram E C h) v w h
    Γ ⊢[PRAAx] diagLe (metricGram H Z (v*h) (w*h)) (border N (w*h)) (w*h) :=
  block_cap hh diag cap (dual_metric star nz hg hy metric)

#print axioms dual_metric
#print axioms dual_diagonal

end LeanProofs.IPRA.Analysis.RationalSelectedTests
