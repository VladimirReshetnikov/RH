import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightMeshPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightMeshSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierPolynomialCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelIntegralBound

/-! The right-edge product of the two stored ordinary Mellin polynomials. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredRightProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaIntegralCutoffs (top)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistChoiceCount (gammaExponent)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaGammaFrozenCompact (timeDenominator)
open TwistThetaGammaStripChart (radius factorHeight)
open TwistThetaLeftMellinDetectorPolynomial (taylorPrecision)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaOrdinaryRightGammaChart (phaseShift)
open TwistThetaOrdinaryRightGammaFactor (compactIndex frozenPiClock factorObservation)
open TwistThetaOrdinaryRightMeshPolynomial (sharedLogCap originPolynomialError literal_polynomial_distance stored_product_estimate)
open TwistThetaOrdinaryRightMeshSchedule (scheduleOnWindow accuracyDenominator cutoffDemand literal_detector_comparison_on_window)
open TwistThetaPanelIntegralBound (panelPrecision)
open TwistThetaStripMollifierPolynomialCap (approximationCost)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaCommonChartSchedule (reciprocal_columns_paid)
open TwistThetaNativeReciprocalSchedule (tailScale)
open GaussianRationalHorner (positive_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row clock pays the detector precision and the error of replacing
both right-edge factors at the supplied strip mollifier bound. -/
def polynomialRowFloor (t z h E T k C : PTm n) : PTm n :=
  let J := scheduleOnWindow t z h E T k zero zero
  let A := originPolynomialError T J.timeDenominator
  panelPrecision (coefficientCutoff t) t+
    taylorPrecision t+binaryLength ((C+num 8)*A*t+approximationCost t (T+one))

/-- One row clock pays the original detector, both stored-polynomial
comparisons and the upper/lower strip norm comparison. -/
theorem polynomial_row_payments (t z h E T k C r : PTm n)
    (late : Γ ⊢[PRAAx] le (polynomialRowFloor t z h E T k C) r) :
    let J := scheduleOnWindow t z h E T k zero zero
    let A := originPolynomialError T J.timeDenominator
    Γ ⊢[PRAAx] le (panelPrecision (coefficientCutoff t) t) r ⋏ le (taylorPrecision t) r ⋏
      le (approximationCost t (T+one)) (unit r) ⋏ le ((C+num 8)*A*t) (unit r) := by
  intro J A
  let X := (C+num 8)*A*t
  let Y := approximationCost t (T+one)
  have clock : Γ ⊢[PRAAx] le (binaryLength (X+Y)) r := le_trans (le_add_left _ _) late
  have budget := le_trans (binary_length_correct (X+Y)).andE₁
    (GaussianExponentialReference.unit_monotone clock)
  ipra_split!
  · exact le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) late
  · exact le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) late
  · exact le_trans (le_add_left Y X) budget
  · exact le_trans (le_add_right X Y) budget

#print axioms polynomial_row_payments

set_option maxHeartbeats 650000 in
/-- Transfer the sharp literal comparison to the stored polynomials. -/
theorem stored_right_product (d t z h D E T k C : PTm n) (B : ZT n)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le (num 16) T)
    (head : Γ ⊢[PRAAx] le (cutoffDemand t) E) (tail : Γ ⊢[PRAAx] le (cutoffDemand t) T) :
    let a := binaryLength (accuracyDenominator t)
    let b := compactIndex a h D one B
    let rowFloor := polynomialRowFloor t z h E T k C
    let J := scheduleOnWindow t z h E T k rowFloor zero
    let K := meshFactor t (coefficientCutoff t)
    let R := J.detectorRefinement
    let V := J.timeDenominator
    let S := pred (K*R)
    let H := T*V
    let r := J.rowClock
    let u := centered (shifted (phaseShift D B) D) D
    let M := radius h+one
    let L := sharedLogCap S H V K t R
    let Fp := evaluate (originPolynomial plainBody (S+H) J.columns d V one r zero z M L r) u
    let Gp := evaluate (originPolynomialSlice mobiusBody S H J.columns d V one r zero z M L r) u
    let gamma := factorObservation a h D one B
    (Γ ⊢[PRAAx] le (timeDenominator b (num 4) (radius h)) E) →
    (Γ ⊢[PRAAx] le (top b (num 4) (radius h)) T) →
    (Γ ⊢[PRAAx] le (frozenPiClock a h D one E T z B) k) →
    (Γ ⊢[PRAAx] bounded Gp C one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul Fp Gp) (qmul gamma gamma) (num 25) t ⋏
      lower gamma one (pw two (gammaExponent (factorHeight h)))) := by
  intro a b rowFloor J K R V S H r u M L Fp Gp gamma gammaE gammaT gammaPi cap
  have native := literal_detector_comparison_on_window (succ d) t z h D E T k rowFloor B
    hd odd ht hD hB hE hT head tail gammaE gammaT gammaPi
  ipra_rcases native as ⟨read, hR, _, late, full, product, floor⟩
  have hK : Γ ⊢[PRAAx] le one K := mesh_factor_positive t (coefficientCutoff t) ht
  have hKR := positive_product K R hK hR
  have hV := le_congr (.eqRefl _) read.eqSymm (positive_product _ _ ht hKR)
  have hP : Γ ⊢[PRAAx] le one J.accuracyDenominator := Common.one_le_succ _
  have hC : Γ ⊢[PRAAx] le one J.columns := le_trans (by ipra_pos with [hP] using [tailScale])
    (reciprocal_columns_paid t J.accuracyDenominator)
  have short : Γ ⊢[PRAAx] le S (K*R) :=
    le_congr (.eqRefl S) (Common.pos_of_one_le hKR).eqSymm (le_succ_self S)
  have hSV := le_trans short (le_congr (one_mul (K*R)) read.eqSymm (mul_le_mul_right (K*R) ht))
  have room : Γ ⊢[PRAAx] le (S+H) ((T+one)*V) := by
    have address : Γ ⊢[PRAAx] V+H ≐ (T+one)*V := by dsimp only [H]; ipra_ring
    exact le_congr (.eqRefl _) address (add_le_add₂ hSV (le_refl H))
  let e := originPolynomialError T V
  let w := phaseShift D B
  let y := TwistThetaRightPhase.gridData r w D V
  let F := TwistThetaRightOriginGrid.originGrid plainBody TwistThetaRightPhase.gridPhase
    (S+H) J.columns (succ d) V one r zero z y
  let G := TwistThetaRightMollifierCut.mollifierGrid mobiusBody TwistThetaRightPhase.gridPhase
    S H J.columns (succ d) V one r zero z y
  have approx := literal_polynomial_distance d t z h D V K R S H T J.columns r B hD hV hB hC room
  ipra_rcases approx as ⟨_, first, second⟩
  let cost := (C+num 8)*e*t
  have budget : Γ ⊢[PRAAx] le cost (unit r) :=
    (polynomial_row_payments t z h E T k C r late).andE₂.andE₂.andE₂
  have funded : Γ ⊢[PRAAx] le ((e*C+num 4*(e+e))*t) (num 4*unit r) := by
    have charge : Γ ⊢[PRAAx] (e*C+num 4*(e+e))*t ≐ cost := by
      dsimp only [cost]
      ipra_ring
    have room : Γ ⊢[PRAAx] le (unit r) (num 4*unit r) :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit r) (by ipra_pos))
    exact le_congr charge.eqSymm (.eqRefl _) (le_trans budget room)
  ipra_split
  · exact stored_product_estimate F G Fp Gp gamma C e (unit r) t ht (GaussianCoefficientNameBounds.unit_positive r)
      full cap first second product funded
  · exact floor

#print axioms stored_right_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStoredRightProduct
