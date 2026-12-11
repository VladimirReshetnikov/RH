import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideRightSchedule

/-! Substitution through the explicit quadrature and observation clocks.
These identities let the same contour grid be read under the binders
for its spectral points. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourClockSubst

open_ipra
open LeanProofs.IPRA.Analysis

ipra_subst GaussianEulerPowerIncrement.curvature [GaussianEulerPowerIncrement.productRemainder,
  GaussianEulerCompactPowerMajorant.majorant, GaussianEulerCompactPowerMajorant.exponentRadius,
  GaussianCompactLogarithmBounds.radius, pw]

ipra_subst PrimeRemainderDirectTwistedColumn.twistCost [CharacterCyclicRootMultiplication.cyclicProductBudget,
  CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget, pw]
ipra_subst PrimeRemainderLegendreSampleReadback.twistPhaseClock [CharacterHalfTurnReadback.halfTurnClock,
  CharacterCyclicRootMultiplication.cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget, CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterSeparation.halfTurnPrecision, CharacterRootQuarterFactors.separationFactor,
  CharacterRootQuarterProduct.fourthPowerBudget, RawExponentTableProgram.subst_totientT, pw]

ipra_subst RetainedEulerQuotientSchedule.lowerDen [RetainedMobiusRightStripLower.denominatorLinear]
ipra_subst TwistScheduleCutoff.cutoffSlope [TwistScheduleCutoff.highConst,TwistScheduleCutoff.lowConst]
ipra_subst MellinTwistClassSum.columnError
ipra_subst StageOneOverlapLogDerivative.progressionPrecision [PrimeRemainderRetainedDerivativeClock.logPrecision,
  StageOneOverlapLogDerivative.workingPrecision, StageOneOverlapLogDerivative.comparisonCost,
  StageOneOverlapLogDerivative.perturbationCost, StageOneOverlapLogDerivative.divisor,
  StageOneOverlapLogDerivative.logNorm, RetainedMobiusRightStripLower.denominatorLinear]
ipra_subst RetainedEulerQuotientSchedule.observation [RetainedEulerQuotientSchedule.quotientCost]
ipra_subst RetainedEulerQuotientSchedule.cutoff [RetainedEulerQuotientSchedule.accuracy,
  RetainedVaryingEulerProduct.threshold, GaussianDyadicHyperbolaTail.thresholdAt,
  GaussianDyadicHyperbolaTail.lowScaleAt, GaussianDyadicHyperbolaTail.splitAt,
  GaussianDyadicHyperbolaTail.highScaleAt]

@[simp] theorem subst_logError {n m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (RetainedVaryingEulerCoefficient.logError x) =
      RetainedVaryingEulerCoefficient.logError (Syn.subst σ x) := by
  change Syn.subst σ (pw (num 3) (num 8)*num 3*RetainedValuationLogarithm.valuationError (succ x) x) =
    pw (num 3) (num 8)*num 3*RetainedValuationLogarithm.valuationError (succ (Syn.subst σ x)) (Syn.subst σ x)
  simp [RetainedValuationLogarithm.valuationError,pw]

ipra_subst RetainedEulerQuotientSchedule.precision [RetainedEulerQuotientSchedule.coefficientCost]
ipra_subst StageOneOverlapClassSum.nameClock
ipra_subst StageOneOverlapClassSum.headCutoff
ipra_subst StageOneOverlapClassSum.headPrecision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourClockSubst
