import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticePlane
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphModel

/-! # Symmetry of a metric presented by a split chart -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockPartitions (interchange)
open RationalBlockTriangular (matNeg matEq_vcatMat matEq_hcatMat matNeg_congr_matEq
  transpose_vcatMat transpose_hcatMat transpose_identityMat transpose_zeroMat)
open RationalBorderMetric (symmetric_block)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matNeg metricGram metricGram_symmetric)
open RationalOrthogonalBasis (symmetric_congr_matEq)
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose symmetric_to_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C p h r W d V : PTm n}

theorem hyper_symmetric (r : PTm n) : Γ ⊢[PRAAx] symmetric (hyper r) (r+r) := by
  have z := transpose_zeroMat (Γ := Γ) r r
  have j := matEq_trans (transpose_matNeg (Γ := Γ) (identityMat r) r r)
    (matNeg_congr_matEq (transpose_identityMat r))
  refine symmetric_of_matEq_transpose (matEq_trans (transpose_vcatMat _ _ r r (r+r)) ?_)
  refine matEq_trans (matEq_hcatMat (transpose_hcatMat _ _ r r r) (transpose_hcatMat _ _ r r r)) ?_
  exact matEq_trans (interchange _ _ _ _ r r r r)
    (matEq_vcatMat (matEq_hcatMat z j) (matEq_hcatMat j z))

theorem model_symmetric (r : PTm n) (sj : Γ ⊢[PRAAx] symmetric J p)
    (sc : Γ ⊢[PRAAx] symmetric C h) :
    Γ ⊢[PRAAx] symmetric (model J C p h r) (p+h+(r+r)) := by
  have neg := symmetric_of_matEq_transpose (matEq_trans (transpose_matNeg C h h)
    (matNeg_congr_matEq (symmetric_to_matEq_transpose sc)))
  exact symmetric_block _ _ _ _ (symmetric_block _ _ _ _ sj neg) (hyper_symmetric r)

theorem chart_symmetric (sj : Γ ⊢[PRAAx] symmetric J p) (sc : Γ ⊢[PRAAx] symmetric C h)
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) V (p+h+(r+r)) d) W d d) :
    Γ ⊢[PRAAx] symmetric W d :=
  symmetric_congr_matEq gram (metricGram_symmetric _ _ _ _ (model_symmetric r sj sc))

#print axioms hyper_symmetric
#print axioms chart_symmetric

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
