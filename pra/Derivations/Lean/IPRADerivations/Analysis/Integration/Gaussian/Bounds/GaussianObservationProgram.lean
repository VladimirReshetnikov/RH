import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianMatrixObservation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixScaleBound

/-! # Computing a weighted Gaussian observation in a program

Project the grid to individual arithmetic terms so that substitution
can pass through a grid query while its two word programs stay fixed.
Use `with_reducible ipra_eval!` to keep the clocks folded when reading
packed parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianMatrixEnergy (scaledBody)

namespace GaussianGridClock

ipra_subst precision [threshold,budget,GaussianGridRadialRate.error,GaussianNameRingLaws.three]

#print axioms subst_precision

end GaussianGridClock

namespace GaussianMassReserve

ipra_subst precision

#print axioms subst_precision

end GaussianMassReserve

namespace GaussianScale

ipra_subst scaleNumerator

#print axioms subst_scaleNumerator

end GaussianScale

namespace GaussianTensorMass

ipra_subst [axisPoint,pairPoint]

#print axioms subst_axisPoint
#print axioms subst_pairPoint

end GaussianTensorMass

namespace GaussianComplexMass

ipra_subst [densityPoint,complexPoint,pairClock,componentClock]

#print axioms subst_densityPoint
#print axioms subst_complexPoint
#print axioms subst_pairClock
#print axioms subst_componentClock

end GaussianComplexMass

namespace GaussianEvenMomentWholeLine

ipra_subst clock
ipra_subst lowerDenominator [GaussianGammaIntegralCutoffs.etaDen,
  GaussianGammaIntegralCutoffs.height,GaussianGammaIntegralCutoffs.tailCoefficient]
ipra_subst [upperEndpoint,span,count]

#print axioms subst_clock
#print axioms subst_lowerDenominator
#print axioms subst_upperEndpoint
#print axioms subst_span
#print axioms subst_count

end GaussianEvenMomentWholeLine

namespace GaussianGridMatrix

variable {n : ℕ}

def mesh (scale J k extra xπ : PTm n) := (grid scale J k extra xπ).mesh
def span (scale J k extra xπ : PTm n) := (grid scale J k extra xπ).span
def denominator (scale J k extra xπ : PTm n) := (grid scale J k extra xπ).denominator
def factor (scale J k extra xπ : PTm n) := (grid scale J k extra xπ).factor

ipra_subst [mesh,span,denominator,factor] [grid]

def weightedSample (F H : PTm 2) (scale J k extra xπ params z m s : PTm n) :=
  (grid scale J k extra xπ).sample (scaledBody F H) J (pairT (pairT z params) (pairT m s)) m s

ipra_subst weightedSample {l} [Grid.sample,Grid.size,grid]

#print axioms subst_mesh
#print axioms subst_span
#print axioms subst_denominator
#print axioms subst_factor
#print axioms subst_weightedSample

end GaussianGridMatrix

end LeanProofs.IPRA.Analysis
