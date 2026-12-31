import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorValuation

/-! # Orthogonal Kronecker factors in the regular trace metric

The block adjoint of A ⊗ S is Aᵀ ⊗ S†. Thus the product of two
such maps with the second adjointed inherits the precision of SR†
whenever the two coefficient matrices are locally integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 43000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat)
open RationalKroneckerProduct (matKron transpose_matKron matMul_matKron matKron_congr_matEq
  integralRect_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint matSub_zero_right)
open RationalMatrixTranspose (integralRect_transpose)
open RationalMatrixValuation (modAt of_equal tensor_integral_left)
open RationalPositiveDefiniteInverse (ratInv)
open RationalStarAlgebraTraceForm (blockMetric starAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E a C T A B S R m r u h : PTm n}

theorem RationalStarAlgebraTraceForm.starAdjoint_matKron (T A S m r h : PTm n) :
    Γ ⊢[PRAAx] matEq (starAdjoint T (matKron A S m r h h) m r h)
      (matKron (transpose A m r) (metricAdjoint T S h) r m h h) (r*h) (m*h) := by
  have right := matEq_trans
    (matMul_congr_left (blockMetric T m h) _ _ (m*h) (transpose_matKron (Γ := Γ) A S m r h h))
    (matMul_matKron _ _ (identityMat m) T r m m h h h)
  unfold starAdjoint metricAdjoint
  refine matEq_trans (matMul_congr_right _ _ _ _ right)
    (matEq_trans (matMul_matKron (identityMat r) (ratInv T h) _ _ r r m h h h) ?_)
  exact matKron_congr_matEq (matEq_trans (matMul_id_left _ _ _) (matMul_id_right _ _ _))
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))

open RationalStarAlgebraTraceForm (starAdjoint_matKron)

theorem RationalMatrixValuation.orthogonal_kron_at (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m r) (ib : Γ ⊢[PRAAx] integralRect p B u r)
    (orth : Γ ⊢[PRAAx] modAt p k (matMul S (metricAdjoint T R h) h h h) (zeroMat h h) h h) :
    Γ ⊢[PRAAx] modAt p k (matMul (matKron A S m r h h)
      (starAdjoint T (matKron B R u r h h) u r h) (m*h) (r*h) (u*h))
      (zeroMat (m*h) (u*h)) (m*h) (u*h) := by
  have prod := matEq_trans
    (matMul_congr_right (matKron A S m r h h) (m*h) _ _
      (starAdjoint_matKron (Γ := Γ) T B R u r h))
    (matMul_matKron _ _ _ _ m r u h h h)
  have coeff := integralRect_matMul _ _ _ _ _ _ hp ia (integralRect_transpose _ _ _ _ ib)
  have small := of_equal hp (matEq_symm (matSub_zero_right _ _ _)) orth
  exact of_equal hp (matEq_trans (matSub_zero_right _ _ _) prod) (tensor_integral_left hp coeff small)

#print axioms RationalStarAlgebraTraceForm.starAdjoint_matKron
#print axioms RationalMatrixValuation.orthogonal_kron_at

end LeanProofs.IPRA.Analysis
