import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMeasure
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryVolume

/-! # Frame minor times ambient volume

A change of chart by an isometry preserves the ambient volume.
Thus the moving part of the stacked determinant is exactly the
unscaled frame minor. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants.TracePair (frameMinor)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (isometry_nonzero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p h d t F G J C N : PTm n}

theorem frame_volume (x : Coordinates n) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    let r := t*h
    let z := x.compose F p h d r
    let Y := x.pulled F p h d r
    let M := x.products Y N h r d
    let S := x.targetRows z p h d r
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d) →
    (Γ ⊢[PRAAx] nonzero (determinant M (r+h))) →
    (Γ ⊢[PRAAx] integerRect (matMul x.constraint Y r d (r+h)) r (r+h)) →
    (Γ ⊢[PRAAx] integerRect (matMul x.negPart Y h d (r+h)) h (r+h)) →
    (Γ ⊢[PRAAx] nonzero (determinant S d) ⋏ rationalEq (scalarAbs (determinant S d))
      (multiply (natCode (frameMinor M N t h)) (scalarAbs (determinant (x.chart p h d r) d)))) := by
  intro r z Y M S gram prod top bot
  have tail := x.pulled_tail dim (x.chart_nonzero dim gram nzG) (isometry_nonzero nzG iso)
  have vol := x.chart_volume z dim (x.compose_nonzero dim gram nzG iso) tail.andE₁ tail.andE₂ prod
  have comp := x.chart_compose (Γ := Γ) F p h d (t*h)
  ipra_rw [← dim] at comp using [subst_matEq,subst_matMul]
  refine .andI vol.andE₁ (rationalEq_trans vol.andE₂
    (rationalEq_multiply_congr (x.frame_measure hn top bot) ?_))
  exact rationalEq_trans (abs_congr (determinant_congr_matEq _ _ d comp))
    (chart_isometry_volume _ nzG iso)

#print axioms frame_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
