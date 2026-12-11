import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedRightGridProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryScheduledRight

/-! On the common stored window, the retained primitive theta and
its Möbius suffix compare to the native Gamma square. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRightWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistChoiceCount (gammaExponent)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody rawCharacterBody rawMobiusCharacterBody)
open TwistThetaCoefficientPhaseTransfer (rowError)
open TwistThetaCommonChartMesh (common_denominator detector_refinement_positive)
open TwistThetaCommonChartSchedule (reciprocal_columns_paid)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaGammaStripChart (radius factorHeight)
open TwistThetaNativeReciprocalSchedule (tailScale)
open TwistThetaOrdinaryRightGammaChart (phaseShift phase_shift_real)
open TwistThetaOrdinaryRightGammaFactor (eulerLipschitz factorObservation)
open TwistThetaOrdinaryRightMeshSchedule (cutoffDemand accuracyDenominator)
open TwistThetaOrdinaryScheduledRight (ordinary_scheduled_right)
open TwistThetaOrdinaryStoredRightProduct (polynomialRowFloor)
open TwistThetaOrdinaryUniformRight (uniformSchedule lowerTime upperTime right_window_payments_for_parity)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one)
open TwistThetaRetainedRightGridProduct (normalized_full normalized_suffix)
open TwistThetaRightGridSchedule (commonClock meshDemand)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightProductAssembly (productError)
open TwistThetaRightScheduledGridCap (grid_columns)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_grid (d Q o s t z Y C D : PTm n) (B : ZT n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (Y*D))
    (phasePaid : Γ ⊢[PRAAx] le (num 32*rowError*t) (unit s)) :
    let J := uniformSchedule t z Y C
    let K := meshFactor t (coefficientCutoff t)
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := J.upperTime*V
    let r := J.rowClock
    let j := thetaParity Q o
    let x := data Q o s
    let y := gridData r (phaseShift D B) D V
    let F := originGrid characterBody gridPhase (S+H) J.columns (succ d) V j r x z y
    let M := mollifierGrid mobiusCharacterBody gridPhase S H J.columns (succ d) V j r x z y
    let G := factorObservation J.gammaPrecision Y D j B
    Γ ⊢[PRAAx] le one V ⋏ le one J.columns ⋏ le (S+H) ((J.upperTime+one)*V) ⋏
      le (polynomialRowFloor t z Y J.lowerTimeDenominator J.upperTime J.frozenPiClock C) r ⋏
      bounded F (num 4) one ⋏ distanceBounded (qmul F M) (qmul G G) (num 22) t ⋏
      lower G one (pw two (gammaExponent (factorHeight Y))) := by
  intro J K R V S H r j x y F M G
  let P := J.accuracyDenominator
  let a := J.gammaPrecision
  let N := J.columns
  let E := J.lowerTimeDenominator
  let T := J.upperTime
  let k := J.frozenPiClock
  let J₀ := J.eulerPanels
  let M₀ := J.meshDemand
  let rowFloor := polynomialRowFloor t z Y E T k C
  let c := phaseClock (succ s)+phaseClock r
  let w := phaseShift D B
  have hj := theta_parity_le_one (Γ := Γ) Q o
  ipra_rcases right_window_payments_for_parity t z Y D j B hD hB hj as
    ⟨hE,hT,head,tail,gammaE,gammaT,gammaPi⟩
  have hT₁ : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) hT
  have hE₁ := le_trans Common.one_le_two hE
  have late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c := le_add_right _ _
  have phase : Γ ⊢[PRAAx] le (phaseClock r) c := le_add_left _ _
  have ample : Γ ⊢[PRAAx] le (num 7) (unit (succ s)) := by
    have small : Γ ⊢[PRAAx] le (num 7) (num 32*rowError*t) := by
      ipra_le! with [ht] using [rowError]
    exact le_trans small (le_trans phasePaid (GaussianExponentialReference.unit_monotone (le_succ_self s)))
  have hK := mesh_factor_positive t (coefficientCutoff t) ht
  have hJ₀ : Γ ⊢[PRAAx] le one J₀ := GaussianCompactRiemannName.mesh_positive _ _ _
  have hR := detector_refinement_positive N E M₀ J₀ hE₁ hJ₀
  have hKR := positive_product K R hK hR
  have read : Γ ⊢[PRAAx] V ≐ t*(K*R) :=
    (common_denominator N E t K M₀ J₀).eqTrans (mul_assoc t K R)
  have hV := le_congr (.eqRefl _) read.eqSymm (positive_product _ _ ht hKR)
  have short : Γ ⊢[PRAAx] le S (K*R) :=
    le_congr (.eqRefl S) (Common.pos_of_one_le hKR).eqSymm (le_succ_self S)
  have SV := le_trans short (le_congr (one_mul (K*R)) read.eqSymm (mul_le_mul_right (K*R) ht))
  have room : Γ ⊢[PRAAx] le (S+H) ((T+one)*V) := by
    exact le_congr (.eqRefl _) (by unfold H; ipra_ring) (add_le_add₂ SV (le_refl H))
  have hH : Γ ⊢[PRAAx] le (T*V) (S+H) := le_add_left _ _
  have hVH := le_trans (le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V hT₁)) hH
  let A := productError (num 8) (num 3)*t
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [ht] using [A, productError]
  have hP : Γ ⊢[PRAAx] le two P := Order.succ_le_succ hA
  have productPay : Γ ⊢[PRAAx] le A (num 9*P) :=
    le_trans (le_succ_self A) (le_congr (one_mul P) (.eqRefl _)
      (mul_le_mul_right P (by ipra_le!)))
  have accuracy : Γ ⊢[PRAAx] le P (unit a) := (binary_length_correct _).andE₁
  have columns : Γ ⊢[PRAAx] le (tailScale P*tailScale P) N := reciprocal_columns_paid t P
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_pos using [tailScale]) columns
  let gridClock := commonClock N P (radius Y) E T V
  let gammaClock := TwistThetaOrdinaryRightGammaFactor.phaseClock a Y E T
  have gammaPhase : Γ ⊢[PRAAx] le gammaClock r :=
    le_trans (le_add_left gammaClock gridClock) (le_add_right _ rowFloor)
  have clock : Γ ⊢[PRAAx] le gridClock r :=
    le_trans (le_add_right gridClock gammaClock) (le_add_right _ rowFloor)
  have rowLate : Γ ⊢[PRAAx] le rowFloor r := le_add_left _ _
  have raw := (ordinary_scheduled_right Q o c s (S+H) N E T t K M₀ (succ d) z r a Y D k P t B
    hQ ho hd odd late phase ample hD hB hE hT₁ ht hK hP ht columns head tail gammaE gammaT gammaPi gammaPhase
    accuracy (le_add_right _ _) (le_add_left _ _) productPay) hH clock
  have hw := phase_shift_real (Γ := Γ) D B
  have cols := grid_columns (S+H) N E t K M₀ J₀ j r z r w D
    hE₁ ht hK hJ₀ hD hj hw hVH
  have norm := (normalized_full Q o (succ d) c s S H N V r z w D t G
    hQ ho hN ht late phasePaid) cols raw.andE₂.andE₁ raw.andE₁
  have suffix := (normalized_suffix Q o (succ d) s S H N t K R V r z w D G
    hQ ho hN ht hK hR hD hw read short) norm.andE₁ norm.andE₂
  exact .andI hV (.andI hN (.andI room (.andI rowLate
    (.andI norm.andE₁ (.andI suffix raw.andE₂.andE₂)))))

#print axioms right_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedRightWindow
