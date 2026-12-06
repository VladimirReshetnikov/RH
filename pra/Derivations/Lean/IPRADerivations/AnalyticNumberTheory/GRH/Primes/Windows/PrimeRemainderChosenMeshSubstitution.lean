import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenMeshChart

/-! Scoped substitution for the exact computed corrected chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChosenMeshSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderChosenMeshChart (chart localChartClock chartReportClock)
open PrimeRemainderCorrectedLocalPolynomial (correctedPolynomial)
open PrimeRemainderCorrectedNamedChart (nameClock nameCost)
open PrimeRemainderFineMeshChartClock (meshStage)
open PrimeRemainderFineMeshPrincipalClock (principalMeshStage)
open PrimeRemainderLocalPolynomialClock (localCenterStage)
open PrimeRemainderPrincipalLogDerivative (reportLength)
open PrimeRemainderSignedLocalMean (normalizedPolynomial)
open CenteredGeometricPrimeMoment (Data)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ}

private theorem subst_mesh_stage (σ : Fin n → PTm m) (r q d J a g Q K : PTm n) :
    Syn.subst σ (meshStage r q d J a g Q K) =
      meshStage (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J)
        (Syn.subst σ a) (Syn.subst σ g) (Syn.subst σ Q) (Syn.subst σ K) := by
  unfold meshStage
  simp only [subst_ap2]
  congr 1
  change Syn.subst σ (pairVector 6 ![r,q,d,J,a,g,Q]) =
    pairVector 6 ![Syn.subst σ r,Syn.subst σ q,Syn.subst σ d,Syn.subst σ J,
      Syn.subst σ a,Syn.subst σ g,Syn.subst σ Q]
  simp [pairVector]

private theorem subst_principal_mesh_stage (σ : Fin n → PTm m) (r q J a g Q K : PTm n) :
    Syn.subst σ (principalMeshStage r q J a g Q K) =
      principalMeshStage (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ J)
        (Syn.subst σ a) (Syn.subst σ g) (Syn.subst σ Q) (Syn.subst σ K) := by
  unfold principalMeshStage
  simp only [PTm.subst_add,PrimeRemainderCenterClock.subst_comparison_clock,subst_ap2]
  congr 2
  let B := PrimeRemainderLocalMeshOperands.meshBase a Q
  let B' := PrimeRemainderLocalMeshOperands.meshBase (Syn.subst σ a) (Syn.subst σ Q)
  let S := PrimeRemainderPrincipalSlopeAlignment.reserve
    (PrimeRemainderPrincipalRatioAlignment.workingPrecision
      (PrimeRemainderPrincipalEulerAlignment.rawPrecision r q B) q J) q J
  let S' := PrimeRemainderPrincipalSlopeAlignment.reserve
    (PrimeRemainderPrincipalRatioAlignment.workingPrecision
      (PrimeRemainderPrincipalEulerAlignment.rawPrecision (Syn.subst σ r) (Syn.subst σ q) B')
      (Syn.subst σ q) (Syn.subst σ J)) (Syn.subst σ q) (Syn.subst σ J)
  change Syn.subst σ (pairVector 6 ![q,J,a,g,Q,
      PrimeRemainderRetainedDerivativeClock.stepDen S q J B,PrimeRemainderRetainedDerivativeClock.valuePrecision S q J B]) =
    pairVector 6 ![Syn.subst σ q,Syn.subst σ J,Syn.subst σ a,Syn.subst σ g,Syn.subst σ Q,
      PrimeRemainderRetainedDerivativeClock.stepDen S' (Syn.subst σ q) (Syn.subst σ J) B',
      PrimeRemainderRetainedDerivativeClock.valuePrecision S' (Syn.subst σ q) (Syn.subst σ J) B']
  simp [pairVector,B,B',S,S',PrimeRemainderLocalMeshOperands.subst_meshBase,
    PrimeRemainderPrincipalSlopeAlignment.reserve,PrimeRemainderPrincipalRatioAlignment.workingPrecision,
    PrimeRemainderPrincipalEulerAlignment.rawPrecision,PrimeRemainderRetainedDerivativeClock.stepDen,
    PrimeRemainderRetainedDerivativeClock.valuePrecision,PrimeRemainderRetainedDerivativeClock.stepExponent,
    PrimeRemainderRetainedDerivativeClock.height,PrimeRemainderRetainedDerivativeClock.halfHeight,
    PrimeRemainderRetainedDerivativeClock.rate,PrimeRemainderRetainedDerivativeClock.tailOffset,
    PrimeRemainderRetainedDerivativeClock.logPrecision,PrimeRemainderRetainedRealChart.stepCost,
    PrimeRemainderPrincipalEulerAlignment.eulerPrecision,PrincipalRightVaryingMomentProduct.sourceCutoff,
    PrincipalRightVaryingMomentProduct.namePrecision,PrincipalRightVaryingMomentProduct.rawCap,
    PrimeRemainderPrincipalRatioAlignment.quotientBudget,PrimeRemainderPrincipalRealDerivative.meshError,
    PrimeRemainderPrincipalRatioAlignment.rawFloor,PrimeRemainderPrincipalRealLogDerivative.poleDenominator,
    PrincipalRightUniformDerivative.derivativeCap,PrincipalRightUniformDerivative.outerNumerator,PrincipalRightUniformDerivative.innerNumerator,
    GaussianDyadicHyperbolaTail.thresholdAt,GaussianDyadicHyperbolaTail.splitAt,GaussianDyadicHyperbolaTail.highScaleAt,
    GaussianDyadicHyperbolaTail.lowScaleAt,PTm.subst_num]

theorem subst_chart (σ : Fin n → PTm m) (q d J a g Q K : PTm n) :
    Syn.subst σ (chart q d J a g Q K) =
      chart (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J)
        (Syn.subst σ a) (Syn.subst σ g) (Syn.subst σ Q) (Syn.subst σ K) := by
  simp [chart,localChartClock,chartReportClock,correctedPolynomial,normalizedPolynomial,reportLength,
    subst_mesh_stage,subst_principal_mesh_stage,localCenterStage,nameClock,
    PrimeRemainderCorrectedNamedChart.nameCost,
    PrimeRemainderSignedLocalMean.signedPolynomial,PrimeRemainderSignedLocalMean.meanFactor,
    PrimeRemainderSignedLocalMean.baseOrdinals,PrimeRemainderTwistOrdinal.table,PTm.subst_num,
    PrimeRemainderOriginalLocalTail.principalLocalTruncation,PrimeRemainderOriginalGermJet.principalStage,
    CountedDiskPrincipalSplitChart.reportSplitStage,PrincipalTaylorPrescribedBudget.prescribedStage,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PrimeRemainderPoleDerivativeChart.principalNumerator,
    PrimeRemainderPoleDerivativeChart.principalDenominator,PrimeRemainderOriginalChartNormalization.principalChart,
    PrimeRemainderNormalizedChart.physicalChart,CountedDiskPrincipalPoleCollar.polePoint,
    PrincipalTaylorSplit.source,PrincipalRightUniformDerivative.innerNumerator,
    RetainedLocalEvaluatorAgreement.subst_centeredQuery]

/-- Substitute the chart carrying the original grid and arithmetic scalar programs. -/
theorem subst_selected_chart (σ : Fin n → PTm m) (data : Data) (J : PTm 1) (x Q : PTm n) :
    Syn.subst σ (chart (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x)
      (scalarAt J x) (scalarAt data.grid.scale x) one Q (scalarAt data.grid.order x)) =
    chart (scalarAt data.arithmetic.modulus (Syn.subst σ x)) (scalarAt data.arithmetic.twist (Syn.subst σ x))
      (scalarAt J (Syn.subst σ x)) (scalarAt data.grid.scale (Syn.subst σ x)) one
      (Syn.subst σ Q) (scalarAt data.grid.order (Syn.subst σ x)) := by
  simp only [subst_chart,scalarAt,Syn.subst_subst,one,PTm.subst_zero,PTm.subst_succ]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChosenMeshSubstitution
