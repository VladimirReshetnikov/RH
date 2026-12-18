import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftCompression

/-! # Traces on a metric image

An ambient operator commuting with the metric projector has the
computed Gram compression as its restriction. The two sides of a
trace comparison may use different metrics and ambient dimensions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open RationalArgmin (rationalEq)
open RationalCyclicAction (restricted sameProjectedTraces determinant_of_projected_traces)
open RationalIndependentColumns (metricLeft metric_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector metricProjector_mul_V metricGram)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U H V T m k W G X b : PTm n}

theorem metric_restricted (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (e : Γ ⊢[PRAAx] matEq (matMul U V m m k) (matMul V T m k k) m k) :
    Γ ⊢[PRAAx] restricted U (metricProjector H V m k) V (metricLeft H V m k) T m k :=
  .andI e (.andI (matEq_trans (matMul_assoc _ _ V k k m k) (ratInv_mul_left _ k h))
    (metric_right _ _ _ _))

theorem compressed_restricted (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (c : Γ ⊢[PRAAx] matEq (matMul U (metricProjector H V m k) m m m)
      (matMul (metricProjector H V m k) U m m m) m m) :
    Γ ⊢[PRAAx] restricted U (metricProjector H V m k) V (metricLeft H V m k)
      (compressed H V U m k) m k := by
  let P := metricProjector H V m k
  refine metric_restricted h (matEq_symm (matEq_trans (project _ _ _ _ _) ?_))
  exact matEq_trans (matEq_symm (matMul_assoc P U V m m m k))
    (matEq_trans (matMul_congr_left V m m k (matEq_symm c))
      (matEq_trans (matMul_assoc U P V m m m k)
        (matMul_congr_right U m m k (metricProjector_mul_V _ _ _ _ h))))

theorem compressed_of_projected_traces
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (g : Γ ⊢[PRAAx] nonzero (determinant (metricGram G X b k) k))
    (c : Γ ⊢[PRAAx] matEq (matMul U (metricProjector H V m k) m m m)
      (matMul (metricProjector H V m k) U m m m) m m)
    (f : Γ ⊢[PRAAx] matEq (matMul W (metricProjector G X b k) b b b)
      (matMul (metricProjector G X b k) W b b b) b b)
    (e : Γ ⊢[PRAAx] sameProjectedTraces U (metricProjector H V m k) m
      W (metricProjector G X b k) b k) :
    Γ ⊢[PRAAx] rationalEq (determinant (compressed H V U m k) k)
      (determinant (compressed G X W b k) k) :=
  determinant_of_projected_traces (compressed_restricted h c) (compressed_restricted g f) e

#print axioms metric_restricted
#print axioms compressed_restricted
#print axioms compressed_of_projected_traces

end LeanProofs.IPRA.Analysis.RationalLiftCompression
