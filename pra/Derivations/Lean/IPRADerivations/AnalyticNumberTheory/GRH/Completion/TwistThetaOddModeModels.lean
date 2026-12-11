import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModeAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedCofinalModels

/-! The signed synthesis uses the original odd Fourier model at every
retained frequency and at zero. The mesh and all clocks are chosen
before reading the frequency. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeModels

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierCofinalOddTransform (oddGaussian)
open GaussianFourierCofinalTransform (initialReference gridWithRatioPanels)
open GaussianFourierEnlargedSpatialBudget (enlargedGrid)
open GaussianFourierIntegerMesh (enlargedGridWithRatio)
open GaussianFourierPhasePoint (point subst_point)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product qzero ofGaussian_canonical ofGaussian_represents canonical_unique zero_represents)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right qzero_canonical)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaOddFejerFunding (coefficientError)
open TwistThetaOddModePairs (modelRows)
open TwistThetaOddPeriodizedCofinalFourier (grid phaseClock piClock panelMultiplier periodized_fourier_at)
open TwistThetaOddPeriodizedFourierFold (coefficient_fold coefficient)
open TwistThetaPeriodizedCofinalFourier (chart)
open TwistThetaPeriodizedCofinalModels (data subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

ipra_subst GaussianFourierCofinalOddTransform.oddGaussian [subst_point, GaussianFourierGaussianRecurrence.subst_gaussian,
  GaussianPositiveRationalLogarithm.subst_fraction]

private def modelTerm : PTm 7 :=
  oddGaussian (var 1) (var 2*var 0) (var 3) (var 4) (var 5) (var 6)

def body : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1))) modelTerm

theorem model_at (q e b c d Z j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (data q e b c d Z) ≐ oddGaussian q (e*j) b c d Z := by
  simpa [inst2, body, data, modelTerm] using subst_pairVector_eq (Γ := Γ) modelTerm j ![q,e,b,c,d,Z]

theorem model_zero (q e b c d Z : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] inst2 body zero (data q e b c d Z) ≐ qzero := by
  have zeroPoint : Γ ⊢[PRAAx] point false zero b ≐ qzero :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hb) qzero_canonical hb
      (ofGaussian_represents _ _ hb) (zero_represents b)
  have atZero : Γ ⊢[PRAAx] point false (e*zero) b ≐ point false zero b := by
    ipra_congr (point false (var 0) (var 1) : PTm 2) with [mul_zero e, .eqRefl b] using [subst_point]
  exact (model_at q e b c d Z zero).eqTrans
    ((qmul_congr ((qmul_congr (.eqRefl _) (atZero.eqTrans zeroPoint)).eqTrans (qmul_zero_right _))
      (.eqRefl _)).eqTrans (qmul_zero_left _))

def evaluationClock (M a J c d x : PTm n) : PTm n := (grid M a J c d x).clock

def sampleCount (M a J c d x : PTm n) : PTm n :=
  let g := grid M a J c d x
  (g.spatialDenominator*g.spatialPanels)*J

def endpoint (M a J c d x : PTm n) : PTm n := (grid M a J c d x).height

def scheduledData (M a J c d x : PTm n) : PTm n :=
  let g := grid M a J c d x
  let h := piClock a J c d x
  data (evaluationClock M a J c d x) (two*piNumerator h) (piDenominator h) c d (initialReference g.cutoff c d)

ipra_subst TwistThetaOddPeriodizedSpatialPayment.enlargement
ipra_subst TwistThetaOddPeriodizedCofinalFourier.phaseClock [chart, gridWithRatioPanels, TwistThetaFrozenSpatialQuadrature.cellBudget,
  TwistThetaWrappedFiniteFourierPhase.forwardBudget, CharacterRootConjugateComplement.conjugateBudget,
  CharacterRootComplement.complementProductBudget, CharacterRootPhaseCutoffs.productBudget]
ipra_subst TwistThetaOddPeriodizedCofinalFourier.piClock [chart, gridWithRatioPanels, GaussianRadiusExponentialLipschitzRate.factor]
ipra_subst TwistThetaOddPeriodizedCofinalFourier.panelMultiplier [chart, gridWithRatioPanels]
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

private theorem coefficient_paid (t a J c d v w : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hc : Γ ⊢[PRAAx] le one c)
    (paid : Γ ⊢[PRAAx] le (J*(num 3*coefficientError J c d)*unit t) (unit a))
    (close : Γ ⊢[PRAAx] distanceBounded v w (coefficientError J c d) ((two*c)*unit a)) :
    Γ ⊢[PRAAx] distanceBounded v w one ((two*J)*unit t) := by
  refine distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ (positive_product _ _ Common.one_le_two hc) (unit_positive a))
    (positive_product _ _ (positive_product _ _ Common.one_le_two hJ) (unit_positive t)) ?_ close
  ipra_le sl paid+𝔞 J*𝔞 (coefficientError J c d)*𝔞 (unit t)+𝔞 (unit a)*(1+2*sl hc)

set_option maxHeartbeats 650000 in
theorem coefficient_models (p t a J c d x y M : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hP : Γ ⊢[PRAAx] le one (sampleCount M a J c d x))
    (mesh : Γ ⊢[PRAAx] le (panelMultiplier a J c d) M)
    (paid : Γ ⊢[PRAAx] le (J*(num 3*coefficientError J c d)*unit t) (unit a))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock a J c d)) p) :
    Γ ⊢[PRAAx] modelRows body p (evaluationClock M a J c d x) t c d (sampleCount M a J c d x) J
      (endpoint M a J c d x) (scheduledData M a J c d x) := by
  ipra_enter [hj] with [hJ, hc, hd, hP, mesh, paid, hp] using [modelRows, Syn.shift, phasePrecisionFloor, unit,
    coefficientError, subst_evaluationClock, subst_sampleCount, subst_endpoint, subst_scheduledData,
    TwistThetaOddPeriodizedFourierFold.subst_data, coefficient, PTm.subst_mul, PTm.subst_add]
  ipra_scope j sh Δ shifting [p, t, a, J, c, d, x, y, M]
  let g := grid M' a' J' c' d' x'
  let P := (g.spatialDenominator*g.spatialPanels)*J'
  let h := piClock a' J' c' d' x'
  have raw := periodized_fourier_at p' a' J' j c' d' x' y' M' hJ hj hc hd mesh hp
  have close := coefficient_paid t' a' J' c' d' _ _ hJ hc paid raw
  exact distance_congr (coefficient_fold p' g.clock c' d' P j g.height hP).eqSymm
    (model_at g.clock (two*piNumerator h) (piDenominator h) c' d' (initialReference g.cutoff c' d') j).eqSymm
    (.eqRefl _) (.eqRefl _) close

#print axioms model_zero
#print axioms coefficient_models

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeModels
