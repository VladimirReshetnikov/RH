import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeUniformRows

/-! Scoped readbacks for the scalar programs shared by the uniform
physical Euler and stored-center comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartProgramReadback

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeUniformRows (vertexError)
open CenteredGeometricPrimeMoment (Data)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianGammaRealValues (projection)
open GaussianGeneralFTAConstants (ceilL1)
open PrimeRemainderCenterClock (comparisonClock subst_comparison_clock)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderChartCutoffGrowth (chartStage chartCutoff)
open PrimeRemainderCorrectedNamedChart (nameClock nameCost)
open PrimeRemainderLocalMeshOperands (subst_meshBase)
open PrimeRemainderSignedLocalMean (tailCost retainedTailCost principalTailCost)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderUniformFixedGapMesh (precision)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderVariableFiniteEulerMesh (finiteCutoff)
open PrimeRemainderVariableFiniteEulerName (subst_uniformPrecisionAtGap)
open PrimeRemainderVariableFiniteTransform (workingPrecision)
open RetainedVaryingEulerLogRecurrence (subst_namedCutoff)
open PrincipalRightVaryingMomentName (subst_momentCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ}

theorem subst_chartStage (σ : Fin n → PTm m) (q a Q K : PTm n) :
    Syn.subst σ (chartStage q a Q K) =
      chartStage (Syn.subst σ q) (Syn.subst σ a) (Syn.subst σ Q) (Syn.subst σ K) := by
  simp [chartStage,precision,workingPrecision,subst_uniformPrecisionAtGap,subst_meshBase,PTm.subst_num]

theorem subst_chartCutoff (σ : Fin n → PTm m) (q a Q K : PTm n) :
    Syn.subst σ (chartCutoff q a Q K) =
      chartCutoff (Syn.subst σ q) (Syn.subst σ a) (Syn.subst σ Q) (Syn.subst σ K) := by
  simp [chartCutoff,finiteCutoff,subst_chartStage,subst_namedCutoff,subst_momentCutoff,PTm.subst_num]

theorem subst_chosenCenterClock (σ : Fin n → PTm m) (q J a Q K : PTm n) :
    Syn.subst σ (PrimeRemainderChosenMeshChart.centerClock q J a Q K) =
      PrimeRemainderChosenMeshChart.centerClock (Syn.subst σ q) (Syn.subst σ J)
        (Syn.subst σ a) (Syn.subst σ Q) (Syn.subst σ K) := by
  simp [PrimeRemainderChosenMeshChart.centerClock,nameClock,nameCost,subst_comparison_clock,PTm.subst_num]

theorem subst_uniformCenterCap (σ : Fin n → PTm m) (q d J : PTm n) :
    Syn.subst σ (cap q d J) = cap (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) := by
  let q' := Syn.subst σ q
  let d' := Syn.subst σ d
  let J' := Syn.subst σ J
  change Syn.subst σ (succ (succ (ceilL1 (projection (center (centerClock zero q J) q d J (table q d)))))) =
    succ (succ (ceilL1 (projection (center (centerClock zero q' J') q' d' J' (table q' d')))))
  simp [center,centerClock,table,subst_comparison_clock,q',d',J']

theorem subst_vertexError (σ : Fin n → PTm m) (q d J a K E : PTm n) :
    Syn.subst σ (vertexError q d J a K E) =
      vertexError (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ a) (Syn.subst σ K)
        (Syn.subst σ E) := by
  simp [vertexError,subst_uniformCenterCap,tailCost,retainedTailCost,principalTailCost,
    PrimeRemainderPhysicalLocalTail.fineTailCap,PrimeRemainderLocalQuotientTail.localTailCap,
    PrimeRemainderComputedQuotientTail.tailCap,PrimeRemainderComputedQuotientTail.tableCap,
    PrimeRemainderPoleDerivativeChart.retainedPairCap,
    PrimeRemainderPoleDerivativeChart.principalPairCap,PrimeRemainderOriginalChartNormalization.retainedCap,
    PrimeRemainderOriginalChartNormalization.principalCap,RetainedAxisCenter.centerDenominator,
    RetainedNonrealAxisCenter.shift,RetainedTaylorDegreeBudget.magnitude,RetainedTaylorDegreeBudget.outerNumerator,
    RetainedTaylorDegreeBudget.innerNumerator,PrincipalTaylorUniformCoefficientBound.sourceCoefficientCap,
    PrincipalRightUniformDerivative.outerNumerator,PrincipalRightUniformDerivative.innerNumerator,PTm.subst_num]

/-- Read the exact numerical mesh precision from its unary source program. -/
theorem computed_mesh_precision_at (data : Data) (Q : PTm 1) (x : PTm n) :
    scalarAt (SignedGammaComputedMesh.precision data.grid data.horizon (sourcePos data) (sourceNeg data) (var 0) Q) x =
      SignedGammaComputedMesh.precision data.grid data.horizon (sourcePos data) (sourceNeg data) x (scalarAt Q x) := by
  simp [scalarAt,SignedGammaComputedMesh.precision,SignedGammaGeometricRowPayment.baseClock,
    SignedGammaGeometricRowPayment.rowGain,SignedGammaGeometricAmplitudeBound.weightDenominator,
    Syn.subst_subst,PTm.subst_num]

/-- Read the fixed harmonic interval of the literal node at its exact source parameters. -/
theorem literal_harmonic_horizon_at (S l : PTm 1) (x : PTm n) :
    scalarAt (RationalHarmonicInterval.horizon (succ S) S (PrimeRemainderHarmonicEntryReadback.mesh l)) x =
      RationalHarmonicInterval.horizon (succ (scalarAt S x)) (scalarAt S x)
        (PrimeRemainderHarmonicEntryReadback.mesh (scalarAt l x)) := by
  simp [scalarAt,PrimeRemainderHarmonicEntryReadback.mesh,GaussianHarmonicLogarithmName.clock,
    GammaEulerConstantName.subst_mesh]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartProgramReadback
