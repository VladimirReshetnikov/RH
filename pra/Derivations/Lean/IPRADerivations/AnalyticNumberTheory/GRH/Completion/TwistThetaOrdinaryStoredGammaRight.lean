import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredRightProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGammaPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightScheduledGammaCap

/-! Compare the stored ordinary Gamma polynomial to the original factor
on the same paid right-edge window as the ordinary detector. -/

set_option autoImplicit false
set_option maxHeartbeats 920000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredGammaRight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (coefficient_bound)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaIntegralCutoffs (top)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den distance_symmetric
  distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistThetaCommonChartMesh (rightMesh right_mesh_paid right_mesh_euler_multiple)
open TwistThetaCommonMellinChart (common_log_paid)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaGammaFrozenCompact (timeDenominator)
open TwistThetaGammaStripChart (radius)
open TwistThetaMellinAffinePower (centered)
open TwistThetaMellinFrozenPower (precision)
open TwistThetaOrdinaryRightGammaChart (phaseShift phase_shift_real phase_source)
open TwistThetaOrdinaryRightGammaFactor (compactIndex frozenPiClock factorObservation eulerLipschitz ordinary_compact_factor)
open TwistThetaOrdinaryRightMeshPolynomial (sharedLogCap originPolynomialError)
open TwistThetaOrdinaryRightMeshSchedule (scheduleOnWindow accuracyDenominator cutoffDemand)
open TwistThetaOrdinaryStoredRightProduct (polynomialRowFloor polynomial_row_payments)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightGammaPolynomial (compactGammaPolynomial compact_gamma_polynomial_distance)
open TwistThetaRightGridSchedule (commonClock meshDemand)
open TwistThetaRightProductAssembly (productError)
open TwistThetaRightScheduledGammaCap (scheduled_gamma_cap)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem compact_last_address (E T S : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] S+monus (E*T) one*S ≐ T*(E*S) :=
  ((by ipra_ring : Γ ⊢[PRAAx] S+monus (E*T) one*S ≐ (one+monus (E*T) one)*S).eqTrans
    (congrMul (eq_add_of_le (positive_product E T hE hT)).eqSymm (.eqRefl S))).eqTrans (by ipra_ring)

/-- The stored Gamma polynomial approximates the same original factor
used by the ordinary right product. The error after squaring fits one
reciprocal time unit. -/
theorem stored_gamma_on_window_for_parity (t z h D E T k C₀ j : PTm n) (B : ZT n)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le (num 16) T)
    (head : Γ ⊢[PRAAx] le (cutoffDemand t) E) (tail : Γ ⊢[PRAAx] le (cutoffDemand t) T)
    (hj : Γ ⊢[PRAAx] le j one) :
    let a := binaryLength (accuracyDenominator t)
    let b := compactIndex a h D j B
    let J := scheduleOnWindow t z h E T k (polynomialRowFloor t z h E T k C₀) zero
    let K := meshFactor t (coefficientCutoff t)
    let W := rightMesh t K J.meshDemand J.eulerPanels
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := T*V
    let r := J.rowClock
    let w := phaseShift D B
    let M := radius h+one
    let L := sharedLogCap S H V K t R
    let G := factorObservation a h D j B
    let Gp := evaluate (compactGammaPolynomial J.columns W E T V j r z M L r) (centered (shifted w D) D)
    (Γ ⊢[PRAAx] le (timeDenominator b (num 4) (radius h)) E) →
    (Γ ⊢[PRAAx] le (top b (num 4) (radius h)) T) →
    (Γ ⊢[PRAAx] le (frozenPiClock a h D j E T z B) k) →
    (Γ ⊢[PRAAx] distanceBounded Gp G one (num 8*t) ⋏ bounded Gp (num 4) one ⋏ bounded G (num 3) one) := by
  intro a b J K W R V S H r w M L G Gp gammaE gammaT gammaPi
  let P := J.accuracyDenominator
  let C := J.columns
  let A := J.meshDemand
  let N := J.eulerPanels
  let F := (T*eulerLipschitz h E T k)*unit (TwistThetaFineGammaFactor.referencePrecision a)
  let demand := meshDemand C P (radius h) E T z
  let m := two*(t*K)*succ A
  let U := unit r
  let Q := num 16*t
  let Q₀ := num 8*t
  let H₀ := fineStart C W
  let J₀ := monus (E*T) one*H₀
  have hE₁ := le_trans Common.one_le_two hE
  have hT₁ := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 16)) hT
  have hK := mesh_factor_positive t (coefficientCutoff t) ht
  have hN : Γ ⊢[PRAAx] le one N := GaussianCompactRiemannName.mesh_positive _ _ _
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos with [ht] using [Q]
  have hQ₀ : Γ ⊢[PRAAx] le one Q₀ := by ipra_pos with [ht] using [Q₀]
  have hP : Γ ⊢[PRAAx] le two P := by
    apply Common.succ_le_succ
    ipra_pos with [ht] using [productError]
  have hC : Γ ⊢[PRAAx] le one C := le_trans
    (by ipra_pos with [le_trans Common.one_le_two hP] using [TwistThetaNativeReciprocalSchedule.tailScale])
    (TwistThetaCommonChartSchedule.reciprocal_columns_paid t P)
  have hQP : Γ ⊢[PRAAx] le Q P := by
    change Γ ⊢[PRAAx] le Q (succ (productError (num 8) (num 3)*t))
    ipra_le! using [Q, productError]
  have hm : Γ ⊢[PRAAx] le one m := by ipra_pos with [ht,hK] using [m]
  ipra_rcases (right_mesh_paid t K A N ht hK hN) as ⟨meshSize, hW⟩
  have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
  have hV : Γ ⊢[PRAAx] le one V := by
    change Γ ⊢[PRAAx] le one (E*H₀)
    ipra_pos with [hE₁,hFact,hW] using [H₀,fineStart]
  have mesh : Γ ⊢[PRAAx] le demand W := le_trans (le_add_right demand F) meshSize
  have eulerPaid : Γ ⊢[PRAAx] le F W := le_trans (le_add_left F demand) meshSize
  let gridClock := commonClock C P (radius h) E T V
  let gammaClock := TwistThetaOrdinaryRightGammaFactor.phaseClock a h E T
  have gridPaid : Γ ⊢[PRAAx] le gridClock r := le_trans (le_add_right gridClock gammaClock) (le_add_right _ _)
  have phasePaid : Γ ⊢[PRAAx] le gammaClock r := le_trans (le_add_left gammaClock gridClock) (le_add_right _ _)
  have powPaid : Γ ⊢[PRAAx] le gammaClock (precision M r) :=
    le_trans phasePaid (le_add_right r (binaryLength M))
  have gamma := ordinary_compact_factor a h D j C W E T k r r m z B hD hB hj
    gammaE gammaT gammaPi phasePaid phasePaid hm (right_mesh_euler_multiple t K A N) eulerPaid
  have gammaTaylor := ordinary_compact_factor a h D j C W E T k (precision M r) r m z B hD hB hj
    gammaE gammaT gammaPi powPaid phasePaid hm (right_mesh_euler_multiple t K A N) eulerPaid
  have accuracy : Γ ⊢[PRAAx] le P (unit a) := (binary_length_correct P).andE₁
  have strip := phase_source h D E B hD hE₁ hB
  have cap := scheduled_gamma_cap (S+H) C E T t K A N j z r w D (radius h) P G hC hE hT₁ ht hK hN hD
    hj (phase_shift_real D B) strip hP head tail (le_add_left _ _) mesh gridPaid
    (distance_radius_mono_den (le_trans Common.one_le_two hP) accuracy gamma.andE₁)
  have disk := coefficient_bound (shifted w D) (radius h) D hD strip.andE₂.andE₂
  have logCapPaid : Γ ⊢[PRAAx] le (TwistThetaRightMellinPolynomial.logCap (S+H) V) L :=
    le_trans (common_log_paid (S+H) V K t R).andE₁ (le_add_left _ _)
  have endpoint : Γ ⊢[PRAAx] H₀+J₀ ≐ H := compact_last_address E T H₀ hE₁ hT₁
  have room : Γ ⊢[PRAAx] le (H₀+J₀) (S+H) := le_congr endpoint.eqSymm (.eqRefl _) (le_add_left H S)
  have length : Γ ⊢[PRAAx] le J₀ H := le_congr (.eqRefl _) endpoint (le_add_left J₀ H₀)
  have approx := compact_gamma_polynomial_distance C W E T V j r z M L r w D (S+H) hD hV
    hj disk room logCapPaid
  have late : Γ ⊢[PRAAx] le (polynomialRowFloor t z h E T k C₀) r := le_add_left _ _
  have budget : Γ ⊢[PRAAx] le ((C₀+num 8)*originPolynomialError T V*t) U :=
    (polynomial_row_payments t z h E T k C₀ r late).andE₂.andE₂.andE₂
  have cost : Γ ⊢[PRAAx] le (num 48*T*t) ((C₀+num 8)*originPolynomialError T V*t) := by
    ipra_le! with [hV] using [originPolynomialError]
  have funded : Γ ⊢[PRAAx] le ((J₀*num 3)*Q) (one*(V*U)) := by
    have bound := mul_le_mul_left V (le_trans cost budget)
    exact le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (num 3*Q) length))
      (le_congr (by unfold H Q; ipra_ring) (one_mul _).eqSymm bound)
  have hVU := positive_product V U hV (unit_positive r)
  have first := distance_radius_mono _ _ _ _ _ _ hVU hQ funded approx
  have second := distance_radius_mono_den hQ (le_trans hQP accuracy) gammaTaylor.andE₁
  have near := distance_triangle_same _ _ _ _ _ _ hQ (distance_symmetric _ _ _ _ hQ first) second
  have close : Γ ⊢[PRAAx] distanceBounded Gp G one Q₀ :=
    distance_radius_mono _ _ _ _ _ _ hQ hQ₀ (by unfold Q Q₀; ipra_le!) near
  have capScaled : Γ ⊢[PRAAx] bounded G (num 3*Q₀) Q₀ :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hQ₀ (by ipra_le!) cap
  have capP := norm_from_distance_same hQ₀ close capScaled
  have final : Γ ⊢[PRAAx] bounded Gp (num 4) one :=
    bounded_radius_mono _ _ _ _ _ hQ₀ (le_refl one) (by ipra_le! with [hQ₀]) capP
  exact .andI close (.andI final cap)

theorem stored_gamma_on_window (t z h D E T k C₀ : PTm n) (B : ZT n)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le (num 16) T)
    (head : Γ ⊢[PRAAx] le (cutoffDemand t) E) (tail : Γ ⊢[PRAAx] le (cutoffDemand t) T) :
    let a := binaryLength (accuracyDenominator t)
    let b := compactIndex a h D one B
    let J := scheduleOnWindow t z h E T k (polynomialRowFloor t z h E T k C₀) zero
    let K := meshFactor t (coefficientCutoff t)
    let W := rightMesh t K J.meshDemand J.eulerPanels
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := T*V
    let r := J.rowClock
    let w := phaseShift D B
    let M := radius h+one
    let L := sharedLogCap S H V K t R
    let G := factorObservation a h D one B
    let Gp := evaluate (compactGammaPolynomial J.columns W E T V one r z M L r) (centered (shifted w D) D)
    (Γ ⊢[PRAAx] le (timeDenominator b (num 4) (radius h)) E) →
    (Γ ⊢[PRAAx] le (top b (num 4) (radius h)) T) →
    (Γ ⊢[PRAAx] le (frozenPiClock a h D one E T z B) k) →
    (Γ ⊢[PRAAx] distanceBounded Gp G one (num 8*t) ⋏ bounded Gp (num 4) one ⋏ bounded G (num 3) one) :=
  stored_gamma_on_window_for_parity t z h D E T k C₀ one B ht hD hB hE hT head tail (le_refl one)

#print axioms stored_gamma_on_window_for_parity
#print axioms stored_gamma_on_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredGammaRight
