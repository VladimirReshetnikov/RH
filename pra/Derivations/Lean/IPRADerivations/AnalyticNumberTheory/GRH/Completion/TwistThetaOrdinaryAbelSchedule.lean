import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalHeadChart
import IPRADerivations.Foundations.PowerTactics

/-! The uniform ordinary Mellin chart pays the original Abel head and
its transfer to the stored polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (coefficient)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistThetaCommonChartMesh (common_denominator detector_refinement_positive)
open TwistThetaCommonChartSchedule (columns)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaGammaStripChart (radius)
open TwistThetaLeftMellinFineCells (powerPrecision thetaRadius)
open TwistThetaMellinAffinePower (centered)
open TwistThetaNativeReciprocalSchedule (coefficient_clock_paid)
open TwistThetaOrdinaryAbelHead (headBudget stored_head_at_prime)
open TwistThetaOrdinaryAmplitudes (plainBody)
open TwistThetaOrdinaryRightGammaFactor (phaseClock)
open TwistThetaOrdinaryRightMeshPolynomial (sharedLogCap originPolynomialError)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator scheduleOnWindow)
open TwistThetaOrdinaryStoredRightProduct (polynomialRowFloor polynomial_row_payments)
open TwistThetaOrdinaryUniformRight (lowerTime upperTime uniformSchedule storedLogCap)
open TwistThetaReciprocalHeadChart (seam_divisor_in_columns common_head_cut)
open TwistThetaReciprocalOriginalPolynomial (sliceLogs logsAt)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightGammaUniformWindow (frozenClockCap)
open TwistThetaRightGridSchedule (commonClock reciprocal_clock_paid)
open TwistThetaRightMellinPolynomial (logCap log_at_le_cap)
open TwistThetaRightStagePayment (roundingCost)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 900000 in
/-- The actual coefficient prefix, reciprocal seam, and observation
cost are paid at the uniform strip chart's stored row clock. -/
theorem head_chart_guards (P t z Y C : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] le one t)
    (conductor : Γ ⊢[PRAAx] le P (t*t)) :
    let J := uniformSchedule t z Y C
    let V := J.timeDenominator
    let N := J.columns
    let r := J.rowClock
    let K := meshFactor t (coefficientCutoff t)
    let I := pred (K*J.detectorRefinement)
    let A := quo V (num 16*P)
    Γ ⊢[PRAAx] le one V ⋏ le one N ⋏ le N (unit r) ⋏ le (I*t) V ⋏
      le I V ⋏ le one A ⋏ (num 16*(P*A) ≐ V) ⋏ le (num 5*thetaRadius V*t) (unit r) := by
  intro J V N r K I A
  let E := lowerTime t Y
  let T := upperTime t Y
  let P₀ := accuracyDenominator t
  let a := binaryLength P₀
  let k := frozenClockCap a Y E T z
  let F := polynomialRowFloor t z Y E T k C
  let R := radius Y
  let G := commonClock N P₀ R E T V
  let B := phaseClock a Y E T
  let S := num 4*gridDemand N P₀*roundingCost N R E T V
  have hP₀ : Γ ⊢[PRAAx] le one P₀ := Common.one_le_succ _
  have hE : Γ ⊢[PRAAx] le one E := by ipra_le! using [E, lowerTime]
  have hT : Γ ⊢[PRAAx] le one T := by ipra_le! using [T, upperTime]
  have hN : Γ ⊢[PRAAx] le one N := by
    change Γ ⊢[PRAAx] le one (columns t P₀)
    ipra_pos with [ht] using [columns, coefficientCutoff]
  have hK := mesh_factor_positive t (coefficientCutoff t) ht
  have hMesh : Γ ⊢[PRAAx] le one J.eulerPanels := GaussianCompactRiemannName.mesh_positive _ _ _
  have hRef : Γ ⊢[PRAAx] le one J.detectorRefinement :=
    detector_refinement_positive N E J.meshDemand J.eulerPanels hE hMesh
  have readV : Γ ⊢[PRAAx] V ≐ (t*K)*J.detectorRefinement := common_denominator N E t K J.meshDemand J.eulerPanels
  have hV : Γ ⊢[PRAAx] le one V :=
    le_congr (.eqRefl _) readV.eqSymm (positive_product _ _ (positive_product _ _ ht hK) hRef)
  have readI := Common.pos_of_one_le (GaussianRationalHorner.positive_product _ _ hK hRef)
  have below : Γ ⊢[PRAAx] le I (K*J.detectorRefinement) := le_congr (.eqRefl _) readI.eqSymm (le_succ_self I)
  have fit : Γ ⊢[PRAAx] le (I*t) V :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] t*(K*J.detectorRefinement) ≐ (t*K)*J.detectorRefinement).eqTrans readV.eqSymm)
      (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left t below))
  have short : Γ ⊢[PRAAx] le I V := le_trans
    (le_congr (Common.mul_one_right I) (.eqRefl _) (mul_le_mul_left I ht)) fit
  have gridClock : Γ ⊢[PRAAx] le G r := le_trans (le_add_right G B) (le_add_right _ F)
  have clock := coefficient_clock_paid N P₀ r (reciprocal_clock_paid N P₀ R E T V r gridClock)
  have thetaClock : Γ ⊢[PRAAx] le N (unit r) := le_trans (by ipra_le! with [hN]) clock
  have divisor := seam_divisor_in_columns t P P₀ ht conductor
  have seam := common_head_cut N E t K J.meshDemand J.eulerPanels P hP divisor hE ht hK hMesh
  have weight : Γ ⊢[PRAAx] le one (num 4*gridDemand N P₀) := by
    ipra_pos with [hN, hP₀] using [gridDemand]
  have part : Γ ⊢[PRAAx] le (T*(two*V)) (roundingCost N R E T V) := by
    unfold roundingCost
    ipra_le!
  have gridCost : Γ ⊢[PRAAx] le V S :=
    le_trans (by ipra_le! with [hT] : Γ ⊢[PRAAx] le V (T*(two*V)))
      (le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul weight part))
  have gridPay : Γ ⊢[PRAAx] le V (unit G) :=
    le_trans gridCost (le_trans (binary_length_correct S).andE₁
      (GaussianExponentialReference.unit_monotone (le_add_left (binaryLength S) _)))
  have floorPay : Γ ⊢[PRAAx] le ((C+num 8)*originPolynomialError T V*t) (unit F) :=
    (polynomial_row_payments t z Y E T k C F (le_refl F)).andE₂.andE₂.andE₂
  have floorCost : Γ ⊢[PRAAx] le (num 10*V) ((C+num 8)*originPolynomialError T V) := by
    ipra_le! using [originPolynomialError]
  have floorDyadic : Γ ⊢[PRAAx] le (num 10*V*t) (unit F) :=
    le_trans (mul_le_mul_right t floorCost) floorPay
  have powerRead : Γ ⊢[PRAAx] unit G*unit F ≐ unit (G+F) := by ipra_pow_eq using [unit]
  have room : Γ ⊢[PRAAx] le (G+F) r := add_le_add_right F (le_add_right G B)
  have budget : Γ ⊢[PRAAx] le (num 5*thetaRadius V*t) (unit r) :=
    le_trans (le_congr (by unfold thetaRadius; ipra_ring) powerRead (Common.mul_le_mul gridPay floorDyadic))
      (GaussianExponentialReference.unit_monotone room)
  exact .andI hV (.andI hN (.andI thetaClock (.andI fit (.andI short (.andI seam.andE₁ (.andI seam.andE₂ budget))))))

/-- Every cell of a slice inside a stored prefix uses the same finite
logarithm cap as the full prefix. -/
theorem prefix_slice_logs (A L I V E : PTm n)
    (clip : Γ ⊢[PRAAx] le (A+L) I) (cap : Γ ⊢[PRAAx] le (logCap I V) E) :
    Γ ⊢[PRAAx] sliceLogs A L V E := by
  unfold sliceLogs
  ipra_enter [hi] with [clip, cap] using [TwistThetaRightMellinPolynomial.subst_logCap]
  ipra_scope i sh Δ
  have index : Δ ⊢[PRAAx] lt (sh A+i) (sh A+sh L) :=
    le_congr (add_succ (sh A) i) (.eqRefl _) (add_le_add_left (sh A) hi)
  exact le_trans (log_at_le_cap (sh I) (sh V) (sh A+i) (lt_of_lt_of_le index clip)) cap

set_option maxHeartbeats 850000 in
/-- Any initial segment of the stored plain polynomial lying before the
exact reciprocal seam has a uniform Abel bound plus one Taylor unit. -/
theorem stored_head_on_chart (d t z Y C L w R B : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ht : Γ ⊢[PRAAx] le one t) (conductor : Γ ⊢[PRAAx] le (succ d) (t*t))
    (hB : Γ ⊢[PRAAx] le one B) (phase : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source w R B two)
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) (radius Y+one) one) :
    let J := uniformSchedule t z Y C
    let V := J.timeDenominator
    let r := J.rowClock
    let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
    let A := quo V (num 16*succ d)
    (Γ ⊢[PRAAx] le L I) → (Γ ⊢[PRAAx] le L A) →
    (Γ ⊢[PRAAx] bounded (evaluate (originPolynomial plainBody L J.columns d V one r zero z
      (radius Y+one) (storedLogCap t J) r) (centered w B)) (one+headBudget (succ d)) one) := by
  intro J V r I A clip inside
  let E := storedLogCap t J
  let Hpow := unit r
  ipra_rcases (head_chart_guards (succ d) t z Y C (Common.one_le_succ d) ht conductor)
    as ⟨hV, hN, clock, _fit, short, hA, seam, paid⟩
  have hU : Γ ⊢[PRAAx] le one Hpow := unit_positive r
  have hTh : Γ ⊢[PRAAx] le one (thetaRadius V) := by ipra_pos with [hV] using [thetaRadius]
  have late : Γ ⊢[PRAAx] le r (powerPrecision V Hpow) := by
    apply le_of_pw_two_le
    have budget := (binary_length_correct (Γ := Γ) (two*(thetaRadius V*thetaRadius V)*(Hpow*Hpow))).andE₁
    have rest : Γ ⊢[PRAAx] le one (two*(thetaRadius V*thetaRadius V)*Hpow) := by
      ipra_pos with [hU, hTh]
    exact le_trans (le_congr (one_mul Hpow) (mul_assoc _ _ _) (mul_le_mul_right Hpow rest)) budget
  have logs : Γ ⊢[PRAAx] sliceLogs zero L V E :=
    prefix_slice_logs zero L I V E (le_congr (zero_add L).eqSymm (.eqRefl _) clip) (le_add_right _ _)
  have taylor : Γ ⊢[PRAAx] le (num 5*thetaRadius V*one) (unit r) :=
    le_trans (mul_le_mul_left (num 5*thetaRadius V) ht) paid
  have cap := stored_head_at_prime d A L V J.columns r z Hpow w R B one (radius Y+one) E r
    hA inside hV hN hB (le_refl one) (le_trans clip short) hp odd clock seam phase disk logs late taylor
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (congrAdd (.eqRefl _) (Common.mul_one_right _)) (.eqRefl _) cap

#print axioms head_chart_guards
#print axioms prefix_slice_logs
#print axioms stored_head_on_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelSchedule
