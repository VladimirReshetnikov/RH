import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerPairAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedCofinalFourier

/-! Package all integer modes of one cofinal Gaussian grid in the
literal coefficient model consumed by the native Fejér average. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPeriodizedCofinalModels

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianFourierCofinalTransform (initialReference gridWithRatioPanels)
open GaussianFourierEnlargedSpatialBudget (enlargedGrid)
open GaussianFourierGaussianRecurrence (gaussian subst_gaussian)
open GaussianFourierIntegerMesh (enlargedGridWithRatio)
open GaussianRationalDistanceOrder (distance_congr)
open TwistThetaFejerPairAssembly (coefficientModels)
open TwistThetaGaussianSchedule (piNumerator piDenominator)
open TwistThetaPeriodizedCofinalFourier (grid chart ratioCap phaseClock piClock panelMultiplier periodized_fourier_at)
open TwistThetaPeriodizedFourierFold (coefficient_fold spatialCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (q e b c d Z : PTm n) : PTm n := pairVector 5 ![q,e,b,c,d,Z]
ipra_subst data [pairVector, subst_pairT]

private def modelTerm : PTm 7 :=
  gaussian (var 1) (var 2*var 0) (var 3) (var 4) (var 5) (var 6)

def body : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1))) modelTerm

theorem model_at (q e b c d Z j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (data q e b c d Z) ≐ gaussian q (e*j) b c d Z := by
  simpa [inst2, body, data, modelTerm, subst_gaussian] using subst_pairVector_eq (Γ := Γ) modelTerm j ![q,e,b,c,d,Z]

private def evaluationClock (t J c d x : PTm n) : PTm n := (grid t J c d x).clock

private def sampleCount (t J c d x : PTm n) : PTm n :=
  let g := grid t J c d x
  (g.spatialDenominator*g.spatialPanels)*J

private def endpoint (t J c d x : PTm n) : PTm n := (grid t J c d x).height

def scheduledData (t J c d x : PTm n) : PTm n :=
  let g := grid t J c d x
  let h := piClock t J c d x
  data (evaluationClock t J c d x) (two*piNumerator h) (piDenominator h) c d (initialReference g.cutoff c d)

ipra_subst GaussianFourierGridRate.intercept
ipra_subst GaussianFourierGridRate.curvature [GaussianCyclicExponentialSamples.sampleBound, GaussianNameRingLaws.three]
ipra_subst GaussianFourierGridRate.rounding [GaussianCyclicExponentialSamples.sampleBound]
ipra_subst GaussianFourierGridRate.panels
ipra_subst GaussianEvenMomentWholeLine.lowerDenominator [GaussianGammaIntegralCutoffs.etaDen,
  GaussianGammaIntegralCutoffs.height, GaussianGammaIntegralCutoffs.top, GaussianGammaIntegralCutoffs.tailCoefficient]
ipra_subst GaussianEvenMomentWholeLine.upperEndpoint [GaussianEulerQuadraticUpperEndpoint.preimage,
  GaussianGammaIntegralCutoffs.etaDen, GaussianGammaIntegralCutoffs.height, GaussianGammaIntegralCutoffs.top,
  GaussianGammaIntegralCutoffs.tailCoefficient]
ipra_subst GaussianEvenMomentWholeLine.span [GaussianEulerQuadraticCutoffGeometry.width,
  GaussianGammaIntegralCutoffs.etaDen, GaussianGammaIntegralCutoffs.height, GaussianGammaIntegralCutoffs.top,
  GaussianGammaIntegralCutoffs.tailCoefficient]
ipra_subst GaussianEvenMomentWholeLine.count [GaussianEulerQuadraticKernelCompactName.lipschitz]
ipra_subst GaussianEvenMomentWholeLine.query
ipra_subst GaussianFourierCofinalTransform.initialReference
ipra_subst TwistThetaPeriodizedSpatialPayment.stepCost [GaussianCyclicExponentialSamples.sampleBound, GaussianNameRingLaws.three]
ipra_subst TwistThetaPeriodizedSpatialPayment.clockCost [GaussianCyclicExponentialSamples.sampleBound]
ipra_subst TwistThetaPeriodizedSpatialPayment.enlargement
ipra_subst TwistThetaPeriodizedCofinalFourier.ratioCap
ipra_subst TwistThetaPeriodizedCofinalFourier.phaseClock [chart, gridWithRatioPanels, TwistThetaFrozenSpatialQuadrature.cellBudget,
  TwistThetaWrappedFiniteFourierPhase.forwardBudget, CharacterRootConjugateComplement.conjugateBudget,
  CharacterRootComplement.complementProductBudget, CharacterRootPhaseCutoffs.productBudget]
ipra_subst TwistThetaPeriodizedCofinalFourier.piClock [chart, gridWithRatioPanels, GaussianRadiusExponentialLipschitzRate.factor]
ipra_subst TwistThetaPeriodizedCofinalFourier.panelMultiplier [chart, gridWithRatioPanels]
ipra_subst evaluationClock [grid, enlargedGrid, enlargedGridWithRatio, gridWithRatioPanels,
  piNumerator, piDenominator, GaussianArctangentDivisionAngles.quarterDenominator,
  GaussianGammaHalfPiName.meshAt, GaussianGammaHalfPiName.meshIndex, GaussianGammaHalfPiName.orderAt,
  GaussianGammaHalfPiName.orderIndex, GaussianGammaHalfPiName.clearing, WallisFinite.Dm, BaselQuadrature.Q]
ipra_subst sampleCount [grid, enlargedGrid, enlargedGridWithRatio, gridWithRatioPanels, piNumerator, piDenominator, GaussianArctangentDivisionAngles.quarterDenominator,
  GaussianGammaHalfPiName.meshAt, GaussianGammaHalfPiName.meshIndex, GaussianGammaHalfPiName.orderAt,
  GaussianGammaHalfPiName.orderIndex, GaussianGammaHalfPiName.clearing, WallisFinite.Dm, BaselQuadrature.Q]
ipra_subst endpoint [grid, enlargedGrid, enlargedGridWithRatio, gridWithRatioPanels]
ipra_subst scheduledData [grid, enlargedGrid, enlargedGridWithRatio, gridWithRatioPanels, piNumerator, piDenominator, GaussianArctangentDivisionAngles.quarterDenominator,
  GaussianGammaHalfPiName.meshAt, GaussianGammaHalfPiName.meshIndex, GaussianGammaHalfPiName.orderAt,
  GaussianGammaHalfPiName.orderIndex, GaussianGammaHalfPiName.clearing, WallisFinite.Dm, BaselQuadrature.Q]

set_option maxHeartbeats 650000 in
/-- The literal coefficient model covers every retained positive
frequency and the zero frequency at one exact grid and clock. -/
theorem coefficient_models (p t J c d x y : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hP : Γ ⊢[PRAAx] le one (sampleCount t J c d x))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock t J c d)) p) :
    Γ ⊢[PRAAx] coefficientModels body p (evaluationClock t J c d x) c d (sampleCount t J c d x) J
      (endpoint t J c d x) (scheduledData t J c d x) (num 9) (unit t) := by
  ipra_enter [hj] with [hJ, hc, hd, hP, hp] using [coefficientModels, Syn.shift, phasePrecisionFloor, unit,
    subst_evaluationClock, subst_sampleCount, subst_endpoint, subst_scheduledData,
    TwistThetaPeriodizedFourierFold.subst_data, TwistThetaPeriodizedFourierFold.coefficient]
  let sh (w : PTm n) := Syn.shift w
  let j : PTm (n+1) := var 0
  let g' := grid (sh t) (sh J) (sh c) (sh d) (sh x)
  let P' := (g'.spatialDenominator*g'.spatialPanels)*sh J
  let h := piClock (sh t) (sh J) (sh c) (sh d) (sh x)
  have raw := periodized_fourier_at (sh p) (sh t) (sh J) j (sh c) (sh d) (sh x) (sh y) hJ hj hc hd hp
  exact distance_congr (coefficient_fold (sh p) g'.clock (sh c) (sh d) P' j g'.height hP).eqSymm
    (model_at g'.clock (two*piNumerator h) (piDenominator h) (sh c) (sh d)
      (initialReference g'.cutoff (sh c) (sh d)) j).eqSymm (.eqRefl _) (.eqRefl _) raw

#print axioms coefficient_models

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPeriodizedCofinalModels
