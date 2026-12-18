import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRangeKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOrbitCompression

/-! # Real isometries as Gaussian bases

The Gaussian embedding of a rectangular rational matrix acts in
two identical copies. Its range projector doubles in the same way. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalKroneckerProduct

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matKron_zero_left (B m s u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (zeroMat m s) B m s u v) (zeroMat (m*u) (s*v)) (m*u) (s*v) :=
  matEq_trans (matKron_congr_matEq (matEq_symm (matSub_self (zeroMat m s) m s)) (matEq_refl B u v))
    (matEq_trans (matKron_sub_left _ _ _ _ _ _ _) (matSub_self _ _ _))

end LeanProofs.IPRA.Analysis.RationalKroneckerProduct

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd_congr_matEq matAdd_zero_right transpose_identityMat)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron matKron_zero_left product_id_right matKron_congr_matEq
  metricGram_matKron rectMetricAdjoint_matKron)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (rectMetricAdjoint_congr_matEq)
open RationalRealification (adjoint_id_metric)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V K m s : PTm n}

theorem realified_matrix (V m s : PTm n) :
    Γ ⊢[PRAAx] matEq (realified (matrix V m s) m s)
      (matKron V (identityMat two) m s two two) (m*two) (s*two) :=
  matEq_trans (realified_of_parts (parts_matrix V m s))
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matKron_zero_left _ _ _ _ _))
      (matAdd_zero_right _ _ _))

theorem sourceAdjoint_matrix (V m s : PTm n) :
    Γ ⊢[PRAAx] matEq (sourceAdjoint (identityMat m) (matrix V m s) m s)
      (matKron (transpose V m s) (identityMat two) s m two two) (s*two) (m*two) := by
  refine matEq_trans (rectMetricAdjoint_congr_matEq (realified_matrix V m s)) ?_
  exact matEq_trans (rectMetricAdjoint_matKron _ _ _ _ _ _ _ _ _ _
      (symmetric_positive_nonzero _ s (sym s) (pivots s))
      (symmetric_positive_nonzero _ two (sym two) (pivots two)))
    (matKron_congr_matEq (adjoint_id_metric V m s)
      (matEq_trans (adjoint_id_metric _ _ _) (transpose_identityMat two)))

theorem columnGram_of_real
    (h : Γ ⊢[PRAAx] matEq (matMul (transpose V m s) V s m s) (identityMat s) s s) :
    Γ ⊢[PRAAx] columnGram (matrix V m s) m s := by
  refine matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (realified_matrix V m s))
    (matEq_trans (metricGram_matKron _ _ _ _ _ _ _ _) ?_)
  exact matKron_congr_matEq (matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _)) h)
    (metricGram_id_basis _ _)

theorem rangeKernel_of_real
    (h : Γ ⊢[PRAAx] matEq (matMul V (transpose V m s) m s m) K m m) :
    Γ ⊢[PRAAx] rangeKernel (matrix V m s) K m s := by
  refine matEq_trans (matMul_congr_left _ _ _ _ (realified_matrix V m s))
    (matEq_trans (matMul_congr_right _ _ _ _ (sourceAdjoint_matrix V m s)) ?_)
  exact matEq_trans (product_id_right _ _ _ _ _ _) (matKron_congr_matEq h (matEq_refl _ _ _))

#print axioms columnGram_of_real
#print axioms rangeKernel_of_real

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
