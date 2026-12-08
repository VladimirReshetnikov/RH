import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerContourReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelBound

/-!
# Substitution lemmas for the terms of the model of Newman's method

A derivation under an object-level binder uses the hypotheses of the outer context at shifted
terms. This module proves that substitution commutes with the defined terms that occur in the
hypotheses and in the conclusion of `PrimeWindowTowerModelBound.newman_model_bounded`:

* `subst_guardThreshold`, `subst_uniformStage`: the threshold and the stage floor of the guards;
* `subst_scheduledRadius`, `subst_principalRadius`: the two inverse radii of the disk;
* `subst_diskCap`: the numerator of the bound of the model;
* `subst_reportStage`: the stage of the principal source;
* `subst_newmanModel`, `subst_modelDegree`: the model and its degree.

The lemmas for the definitions nested in these terms are in the namespaces `Real`, `Stage`,
`Near`, `Principal`, `Report` and `Table`. All lemmas are `simp` lemmas.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelLipschitzSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open private scaleBase from
  IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNonrealNewmanScale
open private rawCost from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealAxisCenter
open private curvature mesh from
  IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealScheduledDerivative

/-! ## The threshold of the guards -/

namespace Real

ipra_subst RetainedTaylorValueLipschitz.cap
ipra_subst RetainedEulerCenterReadback.lipschitz
ipra_subst PrimeWindowRealFixedNeighborhood.radiusDenominator
ipra_subst PrimeWindowRealScheduledDerivative.derivativeCap
ipra_subst PrimeWindowRealScheduledLogDerivative.logDerivativeCap
ipra_subst PrimeWindowRealNewmanGuard.threshold
ipra_subst scaleBase
ipra_subst PrimeWindowNonrealNewmanScale.exponentFloor

end Real

ipra_subst PrimeWindowTowerGuard.guardThreshold

/-! ## The uniform stage floor -/

namespace Stage

ipra_subst rawCost
ipra_subst RetainedRealAxisCenter.centerMarginClock
ipra_subst RetainedRealAxisCenter.centerClock
ipra_subst PrimeWindowRealFixedNeighborhood.observationClock
ipra_subst curvature
ipra_subst mesh
ipra_subst PrimeWindowRealScheduledDerivative.derivativePrecision
ipra_subst PrimeWindowRealScheduledLogDerivative.stageFloor

end Stage

ipra_subst PrimeWindowTowerGuardStage.uniformStage

/-! ## The radii and the cap -/

namespace Near

ipra_subst PrimeWindowNearOneDerivativeBound.derivativeCap

end Near

ipra_subst PrimeWindowTowerModelDefect.scheduledRadius

namespace Principal

ipra_subst PrincipalRightUniformDerivative.innerNumerator
ipra_subst PrincipalRightUniformDerivative.outerNumerator
ipra_subst PrincipalRightUniformDerivative.derivativeCap
ipra_subst PrincipalRightUniformDerivative.valueCap
ipra_subst PrimeRemainderPrincipalRealLogDerivative.poleDenominator

end Principal

ipra_subst PrimeWindowTowerModelDefect.principalRadius
ipra_subst PrimeWindowTowerModelBound.diskCap

/-! ## The stage of the principal source -/

namespace Report

ipra_subst PrincipalRightGridFormula.samplingPrecisionT
ipra_subst CountedGridResolutionTerm.majorantT
ipra_subst CountedGridResolutionTerm.precisionExponentT
ipra_subst CountedGridResolutionTerm.resolutionT
ipra_subst PrincipalTaylorPrescribedBudget.prescribedStage
ipra_subst CountedDiskPrincipalSplitChart.reportSplitStage
ipra_subst PrimeRemainderPrincipalLogDerivative.reportLength

end Report

ipra_subst PrimeRemainderPrincipalLogDerivative.reportStage

/-! ## The model -/

namespace Table

ipra_subst PrimeWindowTowerModelCombine.plusOne
ipra_subst PrimeWindowTowerModelCombine.shifted
ipra_subst PrimeWindowTowerModelCombine.poleFactor
ipra_subst PrimeWindowTowerModelCombine.joined
ipra_subst PrimeWindowTowerModelNewman.familyData
ipra_subst PrimeWindowTowerModelNewman.characterSumTable
ipra_subst PrimeWindowTowerModelQuotient.principalTable

end Table

ipra_subst PrimeWindowTowerModelNewman.newmanModel
ipra_subst PrimeWindowTowerContourReduction.modelDegree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelLipschitzSubstitution
