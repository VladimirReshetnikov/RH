import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Recovering the Hermitian condition from the trace form

Symmetry of the trace form gives Gᵀ (I ⊗ T) = (I ⊗ T) G.
Applying the inverse block metric identifies the star adjoint with G. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockHermitian isBlockHermitian_of_starAdjoint_self)
open RationalBlockTriangular (transpose_identityMat)
open RationalKroneckerProduct (transpose_matKron matKron_congr_matEq matMul_matKron matKron_id)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left symmetric_to_matEq_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram basisTraceGram_symmetric
  blockMetric traceForm starAdjoint)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C T G v h : PTm n}

theorem self_of_trace_symmetric (st : Γ ⊢[PRAAx] symmetric T h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T h))
    (sym : Γ ⊢[PRAAx] symmetric (traceForm T G v h) (v*h)) :
    Γ ⊢[PRAAx] matEq (starAdjoint T G v v h) G (v*h) (v*h) := by
  let m := v*h
  let L := blockMetric T v h
  let D := blockMetric (ratInv T h) v h
  have tr := matEq_trans (transpose_matKron (Γ := Γ) (identityMat v) T v v h h)
    (matKron_congr_matEq (transpose_identityMat v) (symmetric_to_matEq_transpose st))
  have flip := matEq_trans (transpose_matMul L G m m m)
    (matMul_congr_right (transpose G m m) m m m tr)
  have adj := matEq_trans (matEq_symm flip) (symmetric_to_matEq_transpose sym)
  have inv := matEq_trans (matMul_matKron (Γ := Γ) (identityMat v) (ratInv T h) (identityMat v) T
      v v v h h h)
    (matEq_trans (matKron_congr_matEq (matMul_id_left (identityMat v) v v) (ratInv_mul_left T h nz))
      (matKron_id v h))
  refine matEq_trans (matMul_congr_right D m m m adj) ?_
  exact matEq_trans (matEq_symm (matMul_assoc D L G m m m m))
    (matEq_trans (matMul_congr_left G m m m inv) (matMul_id_left G m m))

theorem isBlockHermitian_of_trace_symmetric (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a v v h G)
    (sym : Γ ⊢[PRAAx] symmetric (traceForm (basisTraceGram E C h) G v h) (v*h)) :
    Γ ⊢[PRAAx] isBlockHermitian E a C v h G :=
  isBlockHermitian_of_starAdjoint_self E a C v h G star nz hg
    (self_of_trace_symmetric (basisTraceGram_symmetric E a C h star) nz sym)

#print axioms isBlockHermitian_of_trace_symmetric

end LeanProofs.IPRA.Analysis.RationalMetricGraph
