import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.ProjectedDifference
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedRank

/-! # Independent columns retained from the projected grid

Pull back the target metric through an injective map A. The original
difference columns are independent for this metric. Projection can
lose at most the ambient codimension, even when the image of A is
not invariant under the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.SpreadTensorMatrix

open_ipra
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric metricProjector
  metricProjector_trace)
open RationalMetricTraceInequalities (orthProjector_metricProjector)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalIndependentColumns (selectedRank gram_product projected_rank)
open RationalOrthogonalBasis (positivePivots_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_count (G V A L r c z f : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V L r) r))
    (inj : Γ ⊢[PRAAx] positivePivots (metricGram G A L (c*pw (succ z) f)) (c*pw (succ z) f)) :
    let k := c*pw z f
    let Y := projected G V A L r c z f
    Γ ⊢[PRAAx] le (k+r) (selectedRank G Y L k + L) := by
  intro k Y
  let m := c*pw (succ z) f
  let W := rational c z f
  let X := matMul A W L m k
  have pulled := rational_gram (metricGram G A L m) c z f hc hz (metricGram_symmetric G A L m sym) inj
  have gram := positivePivots_congr_matEq (RationalMatrixAlgebra.matEq_symm
    (gram_product G A W L m k)) pulled
  exact projected_rank G (metricProjector G V L r) X L r k sym piv
    (orthProjector_metricProjector G V L r sym nz) (metricProjector_trace G V L r nz)
    (symmetric_positive_nonzero _ _ (metricGram_symmetric G X L k sym) gram)

#print axioms projected_count

end LeanProofs.IPRA.Analysis.SpreadTensorMatrix
