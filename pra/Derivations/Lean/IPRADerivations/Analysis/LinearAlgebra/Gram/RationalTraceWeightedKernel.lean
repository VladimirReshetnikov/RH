import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedSeed

/-! # Remove the trace weight from both sets of constraint equations -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalBlockRank (stack_zero unstack_zero)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T h X d b : PTm n}

theorem weighted_kernel (y : Coordinates n) (F p t : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    let r := t*h
    let x := y.weighted T t h d
    let R (z : Coordinates n) := z.system (z.compose F p h d r) r r d
    (Γ ⊢[PRAAx] matEq (matMul (R x) X (r+r) d b) (zeroMat (r+r) b) (r+r) b) →
    (Γ ⊢[PRAAx] matEq (matMul (R y) X (r+r) d b) (zeroMat (r+r) b) (r+r) b) := by
  intro r x R ker
  let W := blockMetric T t h
  have inv := nonzero_of_rationalEq (value_power two _ t prime_two nz).andE₁
    (determinant_blockMetric T t h)
  have remove (A : PTm n)
      (hz : Γ ⊢[PRAAx] matEq (matMul (matMul W A r r d) X r d b) (zeroMat r b) r b) :
      Γ ⊢[PRAAx] matEq (matMul A X r d b) (zeroMat r b) r b :=
    cancel_left inv (matEq_trans (matEq_symm (matMul_assoc W A X r r d b))
      (matEq_trans hz (matEq_symm (matMul_zero_right r r b W))))
  ipra_rcases unstack_zero ker as ⟨left,right⟩
  refine stack_zero (remove y.constraint left) (remove (matMul y.constraint F r d d) ?_)
  exact matEq_trans (matMul_congr_left X r d b
    (matEq_symm (matMul_assoc W y.constraint F r r d d))) right

#print axioms weighted_kernel

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
