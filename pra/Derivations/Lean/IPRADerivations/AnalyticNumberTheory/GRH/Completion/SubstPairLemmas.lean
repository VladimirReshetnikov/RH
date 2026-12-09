import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairScale

/-!
# Substitution commutes with the scale floor of the two source charts

`PrimeRemainderPairScale.pairScaleFloor q m d J b` is a term built from its five arguments by
defined terms only. This module proves that a substitution commutes with it,

  `Syn.subst σ (pairScaleFloor q m d J b) = pairScaleFloor (σ q) (σ m) (σ d) (σ J) (σ b)`

(`subst_pair_scale_floor`, in exactly the shape of the hypothesis `substPair` of
`BlockNodesLift`, `BlockNodesGuard` and `BlockNodesPole`), by one substitution lemma per defined
term below it, proved bottom-up with `ipra_subst` (each proof unfolds one definition only, the
lemmas of the definitions below it being `simp` lemmas).

## The definition graph

The defined terms (of type `PTm n`, `ZT n` or `Fm PTm n` in a dimension parameter `n`) that
`pairScaleFloor` reaches, found by a traversal of the definition bodies that stops at every
definition that already has a `simp` substitution lemma, are the following 40, in the order in
which their lemmas are proved here (every definition comes after the ones it uses):

* principal analytic caps: `PrincipalRightUniformDerivative.innerNumerator`, `.outerNumerator`,
  `PrimeRemainderOriginalChartNormalization.principalCap`,
  `PrimeRemainderPoleDerivativeChart.principalPairCap`,
  `PrimeRemainderOriginalLocalLeading.principalLeadingCap`,
  `PrimeRemainderCorrectedLeadingBound.chartLeadingCap`;
* arithmetic: `Products.fact`, `pw`;
* leading cost: `SignedGammaPhysicalWindowClock.splitCost`, `PrimeRemainderPairScale.leadingCost`;
* coarse floor: `PrimeRemainderOriginalGermJet.principalThreshold`,
  `PrincipalRightUniformDerivative.derivativeCap`, `.valueCap`,
  `PrimeRemainderPrincipalRealLogDerivative.poleDenominator`, `.collarScale`,
  `PrimeRemainderFineMeshRadius.coarseFloor`, the private `PrimeRemainderPairScale.sourceCost`;
* moments: `SignedGammaGeometricMoments.tailCoefficient`;
* the stages of the principal chart: `PrincipalTaylorStageAgreement.pairCost`,
  `RetainedLocalComparisonSchedule.scale`, `.degreeStage`, `PrincipalTaylorStageAgreement.firstStage`,
  `.observationStage`, `.queryStage`, `PrimeRemainderPrincipalCenterCofinality.meshError`,
  `PrimeRemainderPrincipalLogDerivative.meshExponent`, `.valuePrecision`,
  `PrimeRemainderPrincipalCenterCofinality.pairStage`,
  `PrimeRemainderPrincipalLogDerivative.derivativeStage`, `.quotientCost`, `.quotientClock`,
  `PrimeRemainderCenterClock.comparisonClock`, `PrimeRemainderCenterCofinality.centerClock`;
* the uniform centre cap: `Totient.phi`, `PrimeRemainderCenterObservation.center`, the private
  `PrimeRemainderUniformCenterCap.reference`, `PrimeRemainderUniformCenterCap.cap`;
* the floor: `PrimeRemainderPairScale.windowThreshold`, `SignedGammaMomentBudget.order`,
  `PrimeRemainderPairScale.pairScaleFloor`.

The traversal stops at 26 definitions that already have `simp` substitution lemmas: `succ`, `zero`,
`num`, `one`, `two`, `monus`, `ap2`, `pairT`, `GeneratedExponentTables.count`,
`retainedLeadingCap`, `physicalLeadingCap`, `sourceCoefficientCap`, `QuarticTaylorCoefficientProgram.anchor`,
`retainedThreshold`, `meshThreshold`, `ceilL1`, `projection`, `PrimeRemainderTwistOrdinal.table`,
`binaryLength`, `PrincipalTaylorRawTerminalAgreement.cost`, `GaussianCoefficientNameBounds.unit`,
`quotient`, `qsub`, `GaussianRationalFiniteSum.sum`, `qone`, `naturalPoint`. Closed programs
(`PR k`, `PTm 1`, …) need no lemma: a substitution does not enter them.

Nothing is assumed in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SubstPairLemmas

open_ipra
open private sourceCost from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairScale
open private reference from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderUniformCenterCap

/-! ### The principal analytic caps -/

ipra_subst PrincipalRightUniformDerivative.innerNumerator
ipra_subst PrincipalRightUniformDerivative.outerNumerator
ipra_subst PrimeRemainderOriginalChartNormalization.principalCap
ipra_subst PrimeRemainderPoleDerivativeChart.principalPairCap
ipra_subst PrimeRemainderOriginalLocalLeading.principalLeadingCap
ipra_subst PrimeRemainderCorrectedLeadingBound.chartLeadingCap

/-! ### Arithmetic and the leading cost -/

ipra_subst LeanProofs.IPRA.Analysis.Products.fact
ipra_subst LeanProofs.IPRA.pw
ipra_subst SignedGammaPhysicalWindowClock.splitCost
ipra_subst PrimeRemainderPairScale.leadingCost

/-! ### The coarse floor and the source cost -/

ipra_subst PrimeRemainderOriginalGermJet.principalThreshold
ipra_subst PrincipalRightUniformDerivative.derivativeCap
ipra_subst PrincipalRightUniformDerivative.valueCap
ipra_subst PrimeRemainderPrincipalRealLogDerivative.poleDenominator
ipra_subst PrimeRemainderPrincipalRealLogDerivative.collarScale
ipra_subst PrimeRemainderFineMeshRadius.coarseFloor
ipra_subst sourceCost

/-! ### The tail coefficient of the moments -/

ipra_subst SignedGammaGeometricMoments.tailCoefficient

/-! ### The stages of the principal chart and the centre clock -/

ipra_subst PrincipalTaylorStageAgreement.pairCost
ipra_subst RetainedLocalComparisonSchedule.scale
ipra_subst RetainedLocalComparisonSchedule.degreeStage
ipra_subst PrincipalTaylorStageAgreement.firstStage
ipra_subst PrincipalTaylorStageAgreement.observationStage
ipra_subst PrincipalTaylorStageAgreement.queryStage
ipra_subst PrimeRemainderPrincipalCenterCofinality.meshError
ipra_subst PrimeRemainderPrincipalLogDerivative.meshExponent
ipra_subst PrimeRemainderPrincipalLogDerivative.valuePrecision
ipra_subst PrimeRemainderPrincipalCenterCofinality.pairStage
ipra_subst PrimeRemainderPrincipalLogDerivative.derivativeStage
ipra_subst PrimeRemainderPrincipalLogDerivative.quotientCost
ipra_subst PrimeRemainderPrincipalLogDerivative.quotientClock
ipra_subst PrimeRemainderCenterClock.comparisonClock
ipra_subst PrimeRemainderCenterCofinality.centerClock

/-! ### The uniform centre cap -/

ipra_subst LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi
ipra_subst PrimeRemainderCenterObservation.center
ipra_subst reference
ipra_subst PrimeRemainderUniformCenterCap.cap

/-! ### The scale floor -/

ipra_subst PrimeRemainderPairScale.windowThreshold
ipra_subst SignedGammaMomentBudget.order
ipra_subst PrimeRemainderPairScale.pairScaleFloor

/-- **Substitution commutes with the scale floor of the two source charts**, in the shape of the
hypothesis `substPair` of `BlockNodesLift`. -/
theorem subst_pair_scale_floor : ∀ {k l : ℕ} (σ : Fin k → PTm l) (q m d J b : PTm k),
    Syn.subst σ (PrimeRemainderPairScale.pairScaleFloor q m d J b) =
      PrimeRemainderPairScale.pairScaleFloor (Syn.subst σ q) (Syn.subst σ m) (Syn.subst σ d)
        (Syn.subst σ J) (Syn.subst σ b) :=
  fun σ q m d J b => subst_pairScaleFloor σ q m d J b

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SubstPairLemmas
