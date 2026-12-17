import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrthogonalKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight

/-! # A constraint weight leaves the frame coefficients unchanged -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockPartitions (upper)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalBorderMetric (pairRows)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C G F B Y V p h s d m T : PTm n}

theorem weighted_expansion (x : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(s*h+s*h))
    (sj : Γ ⊢[PRAAx] symmetric J p) (pj : Γ ⊢[PRAAx] positivePivots J p)
    (sc : Γ ⊢[PRAAx] symmetric C h) (pc : Γ ⊢[PRAAx] positivePivots C h)
    (ng : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G Y d d) G d d)
    (fr : Γ ⊢[PRAAx] x.frame F p h (s*h) d)
    (dual : Γ ⊢[PRAAx] matEq (matMul x.dual F (s*h) d (s*h+h)) (upper (s*h) h) (s*h) (s*h+h))
    (map : Γ ⊢[PRAAx] matEq (matMul Y B d d (s*h+h)) F d (s*h+h)) :
    let r := s*h
    let q := x.weighted T s h d
    let W := matMul B V d (r+h) m
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (q.chart p h d r) (p+h+(r+r)) d) G d d) →
    (Γ ⊢[PRAAx] matEq (matMul (pairRows G F d (r+h)) W (r+h) d m) (zeroMat (r+h) m) (r+h) m) →
    (Γ ⊢[PRAAx] matEq (matMul F (matMul (x.tailRows h d r) W (r+h) d m) d (r+h) m) W d m) := by
  intro r q W gram perp
  have nz := q.chart_nonzero dim gram ng
  have nil := matEq_trans (matMul_assoc (blockMetric T s h) x.constraint F r r d (r+h))
    (matEq_trans (matMul_congr_right _ r r (r+h) fr.andE₂.andE₁) (matMul_zero_right _ _ _ _))
  have base : Γ ⊢[PRAAx] q.frame F p h r d := .andI fr.andE₁ (.andI nil fr.andE₂.andE₂)
  have eq := q.orthogonal_expansion (U := V) dim sj pj sc pc nz gram iso base dual map perp
  simpa only [q, weighted, tailRows] using eq

#print axioms weighted_expansion

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
