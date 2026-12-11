import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGammaRadiusTransfer

/-! Compare the actual stored Gamma polynomial at an indexed target
with the original Gamma value on the smaller target-height chart. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryTargetGamma

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RectangularGridIndex (column row last)
open TwistChoiceCount (gammaExponent)
open TwistThetaCommonChartMesh (rightMesh right_mesh_paid right_mesh_euler_multiple)
open TwistThetaCommonMellinChart (common_log_paid)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaGammaStripChart (radius factorHeight)
open TwistThetaMellinAffinePower (centered)
open TwistThetaMellinFrozenPower (precision)
open TwistThetaOrdinaryRightGammaFactor (eulerLipschitz)
open TwistThetaOrdinaryRightMeshPolynomial (originPolynomialError)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryStoredResidual (storedGamma)
open TwistThetaOrdinaryStoredRightProduct (polynomialRowFloor polynomial_row_payments)
open TwistThetaOrdinaryUniformRight (uniformSchedule lowerTime upperTime storedLogCap)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightGammaPolynomial (compact_gamma_polynomial_distance)
open TwistThetaRightGammaUniformWindow (frozenClockCap lowerEndpointCap upperEndpointCap)
open TwistThetaRightProductAssembly (productError)
open TwistThetaStripGammaRadiusTransfer (strip_factor_at_local_height)
open TwistThetaStripGammaWindow (stripFactorObservation strip_endpoint_caps strip_frozen_clock_cap strip_compact_factor)
open TwistThetaStripGrid (denominator width height origin imaginaryNumerator indexed_domain)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator indexed_vertex)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The stored Gamma polynomial retains a quantitative comparison to the
original Mellin factor at the target height. Neither the source Gamma
floor nor the observation error carries the full strip height. -/
theorem stored_gamma_at_target_for_parity (t z Y h C b i j : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b)))
    (targetOrd : Γ ⊢[PRAAx] le (zabs (imaginaryNumerator Y b (row (width b) i))) (h*denominator b))
    (hj : Γ ⊢[PRAAx] le j one) :
    let D := denominator b
    let A := column (width b) i
    let B := imaginaryNumerator Y b (row (width b) i)
    let G := stripFactorObservation (binaryLength (accuracyDenominator t)) h A D j B
    let u := GaussianSquareGrid.node (origin Y) D (width b) i
    Γ ⊢[PRAAx] distanceBounded (evaluate (TwistThetaRetainedStoredResidual.storedGamma j t z Y C) u) G one (num 4*t) ⋏
      lower G one (pw two (gammaExponent (factorHeight h))) := by
  intro D A B G u
  let a := binaryLength (accuracyDenominator t)
  let J := uniformSchedule t z Y C
  let E := J.lowerTimeDenominator
  let T := J.upperTime
  let k := J.frozenPiClock
  let r := J.rowClock
  let V := J.timeDenominator
  let K := meshFactor t (coefficientCutoff t)
  let F := J.columns
  let W := rightMesh t K J.meshDemand J.eulerPanels
  let m := two*(t*K)*succ J.meshDemand
  let P := J.accuracyDenominator
  let S := pred (K*J.detectorRefinement)
  let M := radius Y+one
  let L := storedLogCap t J
  let w := phaseNumerator A D B
  let d := phaseDenominator D
  let Q := num 16*t
  ipra_rcases (indexed_domain Y b i hb hi) as ⟨hD, hA, hB⟩
  ipra_rcases (indexed_vertex Y b i hb hi) as ⟨⟨_, _, _, disk⟩, point⟩
  have hE : Γ ⊢[PRAAx] le one E :=
    le_trans (le_trans Common.one_le_two (le_add_right two _)) (le_add_right _ _)
  have hT : Γ ⊢[PRAAx] le one T := by
    change Γ ⊢[PRAAx] le one (upperTime t Y)
    ipra_le! using [upperTime]
  have hK := mesh_factor_positive t (coefficientCutoff t) ht
  have hN : Γ ⊢[PRAAx] le one J.eulerPanels := GaussianCompactRiemannName.mesh_positive _ _ _
  have hm : Γ ⊢[PRAAx] le one m := by ipra_pos with [ht,hK] using [m]
  ipra_rcases (right_mesh_paid t K J.meshDemand J.eulerPanels ht hK hN) as ⟨meshSize, hW⟩
  have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) F)
  have hV : Γ ⊢[PRAAx] le one V := by
    change Γ ⊢[PRAAx] le one (E*fineStart F W)
    ipra_pos with [hE,hFact,hW] using [fineStart]
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos with [ht] using [Q]
  have prodPaid : Γ ⊢[PRAAx] le Q (unit a) := by
    apply le_trans (b := P) _ (binary_length_correct P).andE₁
    change Γ ⊢[PRAAx] le Q (succ (productError (num 8) (num 3)*t))
    ipra_le! using [Q, productError]
  ipra_rcases (strip_endpoint_caps a Y A D j B hD hA hB hj) as ⟨lowerCap, upperCap⟩
  have lowerDemand : Γ ⊢[PRAAx] le (lowerEndpointCap a Y) E := le_add_left _ _
  have upperDemand : Γ ⊢[PRAAx] le (upperEndpointCap a Y) T := by
    change Γ ⊢[PRAAx] le (upperEndpointCap a Y) (upperTime t Y)
    ipra_le! using [a,upperTime]
  have piPaid : Γ ⊢[PRAAx] le (TwistThetaStripGammaWindow.stripPiClock a Y A D j E T z B) k :=
    strip_frozen_clock_cap a Y A D j E T z B hD hA hB hj
  let F₀ := (T*eulerLipschitz Y E T k)*unit (TwistThetaFineGammaFactor.referencePrecision a)
  have meshPaid : Γ ⊢[PRAAx] le F₀ W := le_trans (le_add_left _ _) meshSize
  let baseClock := TwistThetaFineGammaFactor.rowClock a (radius Y) E T
  have phasePaid : Γ ⊢[PRAAx] le baseClock r :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have powPaid : Γ ⊢[PRAAx] le baseClock (precision M r) := le_trans phasePaid (le_add_right _ _)
  have chart := strip_compact_factor a Y A D j F W E T k (precision M r) r m z B hD hA hB hj
    (le_trans lowerCap lowerDemand) (le_trans upperCap upperDemand) piPaid powPaid phasePaid hm
    (right_mesh_euler_multiple t K J.meshDemand J.eulerPanels) meshPaid
  have localChart := strip_factor_at_local_height a Y h A D j B hD hA hB targetOrd hj
  let start := fineStart F W
  let H := monus (E*T) one*start
  let stop := T*V
  have hET := positive_product E T hE hT
  have terminal : Γ ⊢[PRAAx] start+H ≐ stop :=
    (by unfold H; ipra_ring : Γ ⊢[PRAAx] start+H ≐ (one+monus (E*T) one)*start).eqTrans
      ((congrMul (eq_add_of_le hET).eqSymm (.eqRefl start)).eqTrans
        (by change Γ ⊢[PRAAx] (E*T)*start ≐ T*(E*start); ipra_ring))
  have room : Γ ⊢[PRAAx] le (start+H) (S+stop) :=
    le_congr terminal.eqSymm (.eqRefl _) (le_add_left _ _)
  have length : Γ ⊢[PRAAx] le H stop := le_congr (.eqRefl _) terminal (le_add_left _ _)
  have logPaid : Γ ⊢[PRAAx] le (TwistThetaRightMellinPolynomial.logCap (S+stop) V) L :=
    le_trans (common_log_paid (S+stop) V K t J.detectorRefinement).andE₁ (le_add_left _ _)
  have diskM : Γ ⊢[PRAAx] bounded (GaussianEulerIntegrandName.coefficient (shifted w d) d) M one :=
    bounded_radius_mono_one (le_add_right (radius Y) one) disk
  have hd : Γ ⊢[PRAAx] le one d := by ipra_pos with [hD] using [d, phaseDenominator]
  have polynomial := compact_gamma_polynomial_distance F W E T V j r z M L r w d (S+stop) hd hV hj diskM room logPaid
  have late : Γ ⊢[PRAAx] le (polynomialRowFloor t z Y E T k C) r := le_add_left _ _
  have budget : Γ ⊢[PRAAx] le ((C+num 8)*originPolynomialError T V*t) (unit r) :=
    (polynomial_row_payments t z Y E T k C r late).andE₂.andE₂.andE₂
  have cost : Γ ⊢[PRAAx] le (num 48*T*t) ((C+num 8)*originPolynomialError T V*t) := by
    ipra_le! with [hV] using [originPolynomialError]
  have funded : Γ ⊢[PRAAx] le ((H*num 3)*Q) (one*(V*unit r)) := by
    have bound := mul_le_mul_left V (le_trans cost budget)
    exact le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (num 3*Q) length))
      (le_congr (by unfold stop Q; ipra_ring) (one_mul _).eqSymm bound)
  have first := distance_radius_mono _ _ _ _ _ _ (positive_product V (unit r) hV (unit_positive r)) hQ funded polynomial
  have second := distance_radius_mono_den hQ prodPaid chart.andE₁
  have third := distance_radius_mono_den hQ prodPaid localChart.andE₁
  have near := distance_triangle_same _ _ _ _ _ _ hQ (distance_symmetric _ _ _ _ hQ first)
    (distance_triangle_same _ _ _ _ _ _ hQ second third)
  have reduced := distance_radius_mono _ _ _ _ one (num 4*t) hQ (by ipra_pos with [ht])
    (by unfold Q; ipra_le!) near
  have read := evaluate_congr (.eqRefl (TwistThetaRetainedStoredResidual.storedGamma j t z Y C)) point
  exact .andI (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) reduced) localChart.andE₂

#print axioms stored_gamma_at_target_for_parity

theorem stored_gamma_at_target (t z Y h C b i : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height Y b)))
    (targetOrd : Γ ⊢[PRAAx] le (zabs (imaginaryNumerator Y b (row (width b) i))) (h*denominator b)) :
    let D := denominator b
    let A := column (width b) i
    let B := imaginaryNumerator Y b (row (width b) i)
    let G := stripFactorObservation (binaryLength (accuracyDenominator t)) h A D one B
    let u := GaussianSquareGrid.node (origin Y) D (width b) i
    Γ ⊢[PRAAx] distanceBounded (evaluate (storedGamma t z Y C) u) G one (num 4*t) ⋏
      lower G one (pw two (gammaExponent (factorHeight h))) := by
  exact stored_gamma_at_target_for_parity t z Y h C b i one ht hb hi targetOrd (le_refl one)

#print axioms stored_gamma_at_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryTargetGamma
