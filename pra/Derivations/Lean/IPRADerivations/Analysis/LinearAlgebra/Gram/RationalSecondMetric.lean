import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Reading a pairing of two column blocks from a Gram matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (subMat)
open RationalBlockSchur (blk)
open RationalLocalDefect (matMul_subMat_rows)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalBlockTriangular (transpose_subMat)
open private subMat_matMul from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {e : PTm n}

theorem column_pairing (H E b h i j : PTm n) (hi : Γ ⊢[PRAAx] le (i*h+h) e)
    (hj : Γ ⊢[PRAAx] le (j*h+h) e) :
    Γ ⊢[PRAAx] matEq (pairing H (subMat E zero (i*h) b h) (subMat E zero (j*h) b h) b h)
      (blk (metricGram H E b e) i j h) h h := by
  have rows := matEq_trans (matMul_congr_left H h b b (matEq_symm (transpose_subMat E b e (i*h) h hi)))
    (matMul_subMat_rows (transpose E b e) H (i*h) h e b b hi)
  exact matEq_trans (matMul_congr_left _ h b h rows)
    (matEq_symm (subMat_matMul _ E (i*h) (j*h) h h e b e hi hj))

theorem column_metric (H E b h i : PTm n) (fit : Γ ⊢[PRAAx] le (i*h+h) e) :
    Γ ⊢[PRAAx] matEq (metricGram H (subMat E zero (i*h) b h) b h)
      (blk (metricGram H E b e) i i h) h h :=
  column_pairing H E b h i i fit fit

#print axioms column_pairing
#print axioms column_metric

end LeanProofs.IPRA.Analysis.RationalSelectedTests
