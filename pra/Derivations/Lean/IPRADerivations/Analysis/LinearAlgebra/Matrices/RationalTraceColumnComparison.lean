import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpanComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTraceColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelProjection

/-! # Trace comparison modulo rows of a test matrix

Two actions can have different dimensions and different trace functions.
A common row of weights gives equal weighted traces if the difference
of the trace columns lies in the row span of a test killing a symmetric
coefficient matrix. Apply this to the origin row of a central kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalArgmin (rationalEq rationalEq_congr)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)
open RationalProjectedEnergy (isRow)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c : PTm 2}
  {w x y m r P Q k N S E F : PTm n}

namespace RationalMatrixAverages

private theorem trace_from_row {i A : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (row : Γ ⊢[PRAAx] isRow c A N i w)
    (h : Γ ⊢[PRAAx] matEq P (weighted c U N w x m) m m) (E : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul E P m m m) m ≐
      GaussianPolynomialDeterminantTerms.cell (matMul A (traceColumn U N E m x) N N one) i zero :=
  (matTrace_mul_cyclic E P m m).eqTrans ((matTrace_congr_matEq
    (matMul_congr_left E m m m h)).eqTrans (weighted_trace_column c U w x E m hi row))

theorem compare_trace_columns {i A : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (row : Γ ⊢[PRAAx] isRow c A N i w)
    (h : Γ ⊢[PRAAx] matEq P (weighted c U N w x m) m m)
    (h' : Γ ⊢[PRAAx] matEq Q (weighted c V N w y r) r r)
    (sym : Γ ⊢[PRAAx] symmetric A N)
    (kill : Γ ⊢[PRAAx] matEq (matMul S A k N N) (zeroMat k N) k N)
    (diff : Γ ⊢[PRAAx] sameModuloRows S (traceColumn U N E m x) (traceColumn V N F r y) k N one) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul E P m m m) m) (matTrace (matMul F Q r r r) r) :=
  rationalEq_congr (trace_from_row hi row h E).eqSymm (trace_from_row hi row h' F).eqSymm
    (matEq_at (same_image_mod_rows sym kill diff) hi (le_refl one))

#print axioms compare_trace_columns

end RationalMatrixAverages

namespace RationalProjectedEnergy.Regular

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total total_pos)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalMatrixAverages (weighted traceColumn compare_trace_columns)

variable {q p d f : PTm n}

theorem compare_kernel_traces
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (idem : let N := total q p d f
            Γ ⊢[PRAAx] idempotent (centralKernel c N (args q p d f) w) (one*N))
    (h : Γ ⊢[PRAAx] matEq P (weighted c U (total q p d f) w x m) m m)
    (h' : Γ ⊢[PRAAx] matEq Q (weighted c V (total q p d f) w y r) r r)
    (kill : let N := total q p d f
            Γ ⊢[PRAAx] matEq (matMul S (centralKernel c N (args q p d f) w) k N N) (zeroMat k N) k N)
    (diff : let N := total q p d f
            Γ ⊢[PRAAx] sameModuloRows S (traceColumn U N E m x) (traceColumn V N F r y) k N one) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul E P m m m) m) (matTrace (matMul F Q r r r) r) := by
  dsimp only at idem
  ipra_rw [one_mul] at idem using [subst_idempotent]
  exact compare_trace_columns (total_pos d f hq hp) (kernel_row c d f w hq hp) h h'
    (symmetric_of_central hq hp hc idem) kill diff

#print axioms compare_kernel_traces

end RationalProjectedEnergy.Regular
end LeanProofs.IPRA.Analysis
