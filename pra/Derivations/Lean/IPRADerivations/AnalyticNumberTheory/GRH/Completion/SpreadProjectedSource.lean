import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.ProjectedDifferenceRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaledIsometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedSource

/-! # Projected short columns for the ordinary rank threshold

Let d denote the unconstrained grid dimension. In ambient dimension
L = d the dimension test asks that the target have at least half
the ambient dimension. Larger L consumes part of that allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (rankFraction base farCutoff)
open TerminalLongFormBudget (rankFactor)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra (identityMat matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalIndependentColumns (columnCap scaled_gram selectedRank)
open RationalLocalClearing (clearCost)
open RationalLocalInversion (scaleMat)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (scalarZero)
open SpreadTensorMatrix (projected projected_bounds projected_count)
open Primes (prime)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t c z f : PTm 1)

theorem projected_grid (p T G V A a N L r : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hc : Γ ⊢[PRAAx] le one c) (hf : Γ ⊢[PRAAx] le f (base S n t))
    (level : Γ ⊢[PRAAx] le (pw (base S n t) (num 9)) (succ z))
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V L r) r))
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero a) (unit : Γ ⊢[PRAAx] nonzero a)
    (sim : let d := count c (succ z) f
      Γ ⊢[PRAAx] matEq (metricGram G A L d) (scaleMat a (identityMat d) d d) d d)
    (room : let d := count c (succ z) f
      let K := rankFactor (farCutoff S n t) (base S n t)
      Γ ⊢[PRAAx] le (two*(K+one)*L+d) (two*(K+one)*d+two*r)) :
    let k := count c z f
    let Y := projected G V A L r c z f
    let P := metricProjector G V L r
    Γ ⊢[PRAAx] rankFraction S n t (selectedRank G Y L k) r ⋏
      columnCap G Y L k (multiply a (natCode (pw two f))) ⋏
      le (clearCost p (matMul T Y N L k) N k)
        (clearCost p (matMul T P N L L) N L + clearCost p A L (count c (succ z) f)) := by
  intro k Y P
  let K := rankFactor (farCutoff S n t) (base S n t)
  have fit := source_loss S n t c z f srcF srcG large hf level
  refine .andI ?_ (projected_bounds p T G V A a N L r c z f hp hc fit.andE₁ sym piv nz pos sim)
  have bound := projected_count G V A L r c z f hc fit.andE₁ sym piv nz (scaled_gram G A a L _ sym piv unit sim)
  exact SpreadRamifiedDimension.projected_fraction K _ k L r _ fit.andE₂ room bound

#print axioms projected_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
