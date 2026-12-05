import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalReportNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightReturnedEulerFold
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronComputedCutoffRows

/-! Evaluate the actual marked nonprincipal right edge at the fixed report
height using the finite smoothed prime-power average. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportEulerAverage

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinFullTurnName (fullTurnName)
open ComplexQuarticDyadicTail (dyadic)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (canonical positive_product qadd_canonical qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open QuarticTaylorBudgets (strictBinaryLength strictBinaryLength_positive)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots)
open RetainedLeftReportQuotientBound (report_split_stage_paid)
open RetainedNonprincipalCircleCap (actual_nonprincipal_mark)
open RetainedPerronCommonClosureMesh (commonClosureRefinement)
open RetainedPerronCommonCutoffClocks (commonRefinementBudgetAtHeight commonTurnPrecision)
open RetainedPerronComputedCutoffRows (computed_cutoff_rows_at_height_with_clocks
  refined_window_geometry_at_height_with_refinement)
open RetainedPerronMixedPayments (closingWindingIndex closingWindingIndex_pays coefficientCap
  common_precision_pays cutoffSideBudget cutoffUniformBudget mixed_aggregate_payments_at_height
  precisionCost refinedBudgetDenominator refinedBudgetNumerator uniformMultiplier)
open RetainedPerronMixedRowError (phase_error_denominator_positive)
open RetainedPerronOuterSideCaps (outerSideRadius)
open RetainedPerronTurnNormalization (normalizeContour normalize_contour_distance)
open RetainedPrimePowerEulerName (clock shell fixed_sampling_clock_paid)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator heightNumerator)
open RetainedRightContourEulerRows (signedEulerWindow)
open RetainedRightContourIntegration (quotientSample)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourValueTransfer (valueClock weightNumerator)
open RetainedRightPerronSeparation (euler_window_prime_power_fold)
open RetainedRightPerronSmoothedAverage (sampledAverage scalar_mixed_rows_from_cutoffs
  prime_power_perron_average_mixed_error)
open RetainedRightReturnedEulerFold (returned_euler_window_error)
open RetainedRightReturnedEulerQuotient (comparisonStage)
open RetainedRightScheduledEulerQuotient (observationPrecision)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions)
open RetainedSelectedSignedRectangleClock (selected_height_interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The right-quotient observation already includes both cutoff endpoints. -/
private theorem observation_covers_report_cutoff (v y h q J H : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hH : Γ ⊢[PRAAx] le one H) :
    let s := observationPrecision (succ (valueClock v y h H)) q J
    Γ ⊢[PRAAx] le (y+h) (dyadic (shell s)) := by
  intro s
  let b := two*H*weightNumerator y h
  have Y : Γ ⊢[PRAAx] le one (y+h) := le_trans hy (le_add_right y h)
  have small : Γ ⊢[PRAAx] le (y+h) (pw (y+h) (num 3)) :=
    le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp Y (Common.one_le_succ (num 2)))
  have G : Γ ⊢[PRAAx] le (y+h) (phaseBudget y h) := le_trans small (le_add_right _ _)
  have b₀ : Γ ⊢[PRAAx] le one ((two*H)*num 3) :=
    positive_product _ _ (positive_product _ _ Common.one_le_two hH) (Common.one_le_succ (num 2))
  have grow : Γ ⊢[PRAAx] le (y+h) b :=
    le_congr (one_mul _) (by dsimp only [b,weightNumerator]; ipra_ring) (Common.mul_le_mul b₀ G)
  have logarithm : Γ ⊢[PRAAx] le b (unit (strictBinaryLength b)) :=
    le_trans (le_trans (Common.le_add_monus b one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  have clock : Γ ⊢[PRAAx] le (strictBinaryLength b) (valueClock v y h H) := le_add_left _ _
  have observe : Γ ⊢[PRAAx] le (valueClock v y h H) s :=
    le_trans (le_succ_self _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have shellClock : Γ ⊢[PRAAx] le s (two*shell s) :=
    le_of_eq_add (d := s+num 10) (by unfold shell; ipra_ring)
  exact le_trans grow (le_trans logarithm (unit_monotone (le_trans clock (le_trans observe shellClock))))

/-- The observation on the actual right edge already pays the finite phase
rounding at the upper endpoint of the report's marked height band. -/
private theorem report_phase_rounding_paid (v y h q J H : PTm n)
    (hWin : Γ ⊢[PRAAx] le (succ J) H) :
    let s := observationPrecision (succ (valueClock v y h H)) q J
    Γ ⊢[PRAAx] le (num 24*uniformMultiplier s v*(succ J)*phaseBudget y h) (unit (clock s)) := by
  intro s
  let b := phaseBudget y h
  let W := two*H*weightNumerator y h
  let B := strictBinaryLength W
  let E := num 24*succ J*b
  let X := dyadic (shell s)
  let C := coefficientCap s
  have cost : Γ ⊢[PRAAx] le E (num 4*W) :=
    le_congr (by dsimp only [E]; ipra_ring) (by dsimp only [W,b,weightNumerator]; ipra_ring)
      (mul_le_mul_left (num 24*b) hWin)
  have binary : Γ ⊢[PRAAx] le W (unit B) :=
    le_trans (le_trans (Common.le_add_monus W one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  have power : Γ ⊢[PRAAx] unit (B+two) ≐ num 4*unit B :=
    ((pw_add two B two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))).eqTrans (mul_comm _ _)
  have cover := le_trans cost (le_congr (.eqRefl _) power.eqSymm (mul_le_mul_left (num 4) binary))
  have length : Γ ⊢[PRAAx] le (binaryLength E) (B+two) :=
    (lt_or_le (B+two) (binaryLength E)).orE
      (.botE _ (.impE (binary_length_minimal E (B+two) Prf.hyp0) cover.wk)) Prf.hyp0
  have reserve : Γ ⊢[PRAAx] le (v+(B+two)) (succ (valueClock v y h H)+num 6) :=
    le_of_eq_add (d := num 5) (by dsimp only [B,W,valueClock]; ipra_ring)
  have observation : Γ ⊢[PRAAx] le (v+binaryLength E) s :=
    le_trans (add_le_add_left v length) (le_trans reserve (le_add_right _ _))
  have xeq : Γ ⊢[PRAAx] X ≐ succ (pred X) := Common.pos_of_one_le (unit_positive (two*shell s))
  have predX : Γ ⊢[PRAAx] le (pred X) X := le_congr (.eqRefl _) xeq.eqSymm (le_succ_self _)
  have elapsed : Γ ⊢[PRAAx] le (unit (succ v)) (unit (v+two)) :=
    unit_monotone (le_of_eq_add (d := one) (by ipra_ring))
  have scale : Γ ⊢[PRAAx] le (num 24*uniformMultiplier s v*(succ J)*b)
      (E*C*X*unit (v+two)) :=
    le_congr (by dsimp only [E,C,b,uniformMultiplier,X]; ipra_ring) (by ipra_ring)
      (mul_le_mul_left (E*C) (Common.mul_le_mul predX elapsed))
  exact le_trans scale (fixed_sampling_clock_paid E v s observation)

/-- Only the inverse-square tail is paid by the report height. The
remaining finite errors use the right observation and numerator clocks. -/
private theorem report_uniform_payment (v p y h q J H : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hp : let s := observationPrecision (succ (valueClock v y h H)) q J
      Γ ⊢[PRAAx] le (binaryLength (precisionCost s (phaseBudget y h) (succ J) v)) p) :
    let s := observationPrecision (succ (valueClock v y h H)) q J
    let X := dyadic (shell s)
    let T := closingWindingIndex s v
    Γ ⊢[PRAAx] le (coefficientCap s*refinedBudgetNumerator (phaseBudget y h) X (succ J) T s p h*pred X*unit (succ v))
      (num 64*refinedBudgetDenominator s p h T) := by
  intro s X T
  let b := phaseBudget y h
  let side := coefficientCap s*(num 16*b)*unit (succ v)
  have precise := common_precision_pays s b (succ J) v p hp
  exact (mixed_aggregate_payments_at_height s p b h side (succ J) T v hh (le_refl side)
    (closingWindingIndex_pays s v) precise.andE₁ (report_phase_rounding_paid v y h q J H hWin) precise.andE₂).andE₂

/-- At the original marked nonprincipal height, the computed Perron
cutoff rows and the returned quotient have the same Euler observation.
The original report height pays the inverse-square term. The computed
observation and numerator clocks pay the remaining finite errors. -/
theorem normalized_report_right_against_average (v n₀ y q ordinal H K F t z : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) :
    let h := reportHT y
    let J := reportJT q y
    let r := reportSplitStage q J (reportLT n₀)
    let R := nonprincipalRoots q ordinal J r
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M b
    let s := observationPrecision (succ (valueClock v y h H)) q J
    let X := dyadic (shell s)
    let G := two*shell s
    let T := closingWindingIndex s v
    let p := succ (binaryLength
      (precisionCost s (phaseBudget y h) (succ J) v+(num 12*pw (num 3) (G*outerSideRadius J H)+num 46)))
    let A := commonClosureRefinement J J S₀ U₀ F
    let dSide := num 64*(h*J)
    let aSide := coefficientCap s*(cutoffSideBudget (y+h)+cutoffSideBudget y)
    let Q := unit (succ v)
    (Γ ⊢[PRAAx] le (comparisonStage (valueClock v y h H) q J) (succ r)) →
    (Γ ⊢[PRAAx] le p K) →
    (Γ ⊢[PRAAx] le (commonRefinementBudgetAtHeight p y h G J J S₀ U₀ H T X) F) →
    (Γ ⊢[PRAAx] le (commonTurnPrecision p y h G J J S₀ H T X) t) →
    (Γ ⊢[PRAAx] distanceBounded (normalizeContour t z (quotientSample K y h q ordinal J r (A*S₀) H (A*U₀)))
      (sampledAverage s y h q ordinal) (num 3*dSide+aSide*Q) (Q*dSide)) := by
  intro h J r R N M b S₀ U₀ s X G T p A dSide aSide Q stage hK hF ht
  let S := A*S₀
  let U := A*U₀
  let Z := ap2 fullTurnName t z
  let E := cutoffUniformBudget (y+h) X (succ J) T s p h
  let L := cutoffUniformBudget y X (succ J) T s p h
  let d := h*J
  let f := refinedBudgetDenominator s p h T
  let a := cutoffSideBudget (y+h)+cutoffSideBudget y
  let dPhase := num 64*f
  let aPhase := coefficientCap s*(E+L)*pred X
  let side := num 12*pw (num 3) (G*outerSideRadius J H)+num 46
  have hy₁ : Γ ⊢[PRAAx] le one y := le_trans (Common.one_le_succ (num 99)) hy
  have hh := (report_smoothing_guards y hy).andE₁
  have hJ : Γ ⊢[PRAAx] le two J := by
    unfold J reportJT
    exact le_trans (le_of_eq_add (d := num 8) (by ipra_ring))
      (le_trans (le_add_left (num 10) h) (le_add_right _ _))
  have hJ₁ := le_trans Common.one_le_two hJ
  have hH₁ := le_trans (Common.one_le_succ (Γ := Γ) J) hWin
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hM := height_mesh_positive (Γ := Γ) R
  have hS₀ : Γ ⊢[PRAAx] le one S₀ := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have stage550 := report_split_stage_paid q J (reportLT n₀) hq (strictBinaryLength_positive (two*n₀))
  have hb := (actual_nonprincipal_mark q ordinal J r hq ho stage550).andE₁
  have band := selected_height_interval J N M b hb
  have height : Γ ⊢[PRAAx] le U₀ (S₀*H) := le_trans band.andE₂ (mul_le_mul_left S₀ hWin)
  have geom := refined_window_geometry_at_height_with_refinement s p y h G J J S₀ U₀ H T F hS₀ height hF
  have hx := observation_covers_report_cutoff v y h q J H hy₁ hH₁
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ hh hJ₁
  have hT : Γ ⊢[PRAAx] le one T := Common.one_le_succ _
  have hp : Γ ⊢[PRAAx] le one p := Common.one_le_succ _
  let cost := precisionCost s (phaseBudget y h) (succ J) v
  have paid : Γ ⊢[PRAAx] le (cost+side) (unit p) :=
    le_trans (binary_length_correct (cost+side)).andE₁ (unit_monotone (le_succ_self _))
  have prec := le_trans (le_add_left side cost) paid
  have tail : Γ ⊢[PRAAx] le (binaryLength cost) p :=
    (lt_or_le p (binaryLength cost)).orE
      (.botE _ (.impE (binary_length_minimal cost p Prf.hyp0) (le_trans (le_add_right cost side) paid).wk))
      Prf.hyp0
  have hf : Γ ⊢[PRAAx] le one f := positive_product _ _
    (positive_product _ _ hh (positive_product _ _ hT (unit_positive p)))
    (phase_error_denominator_positive s p h hh)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have hSide := positive_product _ _ h64 hd
  have hPhase := positive_product _ _ h64 hf
  have ratio := positive_product _ _ (unit_positive (succ v)) hSide
  have fixed := report_uniform_payment v p y h q J H hh hWin tail
  have phasePaid : Γ ⊢[PRAAx] le (aPhase*Q) dPhase :=
    le_congr (by dsimp only [aPhase,E,L,cutoffUniformBudget,refinedBudgetNumerator,
      RetainedPerronMixedPayments.windingBudget,RetainedPerronMixedPayments.phaseBudget,
      RetainedPerronMixedRowError.phaseErrorNumerator,phaseBudget,X]; ipra_ring) (.eqRefl _) fixed
  have rows (upper : Bool) :=
    computed_cutoff_rows_at_height_with_clocks K s p y h G J J S₀ U₀ H (succ J) T z F t upper
      hp hy₁ hx (le_refl X) hJ hS₀ hh band.andE₁ band.andE₂ height band.andE₂ hT hK prec hF ht
  have avg := prime_power_perron_average_mixed_error K s y h q ordinal S H U Z a d (E+L) f hq ho hh hd hf hx
    (scalar_mixed_rows_from_cutoffs K s y h S H U Z
      (cutoffSideBudget (y+h)) (cutoffSideBudget y) d E L f geom.andE₂ hh hd hf (rows true) (rows false))
  have average : Γ ⊢[PRAAx] distanceBounded (signedEulerWindow K s y h q ordinal S H U)
      (qmul (qnegative Z) (sampledAverage s y h q ordinal))
      (aSide*dPhase+aPhase*dSide) (dSide*dPhase) :=
    distance_congr (euler_window_prime_power_fold K s y h q ordinal S H U geom.andE₂).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _) avg
  have right : Γ ⊢[PRAAx] distanceBounded (quotientSample K y h q ordinal J r S H U)
      (signedEulerWindow K s y h q ordinal S H U) one (unit v) :=
    returned_euler_window_error v K y h q ordinal J r S H U hy₁ hh hq ho
      geom.andE₁ hH geom.andE₂ (split_success q ordinal J r hq ho stage550) stage
  have target : Γ ⊢[PRAAx] canonical (sampledAverage s y h q ordinal) := by
    unfold sampledAverage RetainedPrimeAverageUnsmoothing.smoothed
    exact qadd_canonical _ _
  have avgPay : Γ ⊢[PRAAx] le ((aSide*dPhase+aPhase*dSide)*(Q*dSide))
      ((dSide+aSide*Q)*(dSide*dPhase)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_left (aSide*dPhase*(Q*dSide)) (mul_le_mul_right (dSide*dSide) phasePaid))
  have avg' := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hSide hPhase) ratio avgPay average
  have rightEq : Γ ⊢[PRAAx] one*(Q*dSide) ≐ (two*dSide)*unit v :=
    (one_mul (Q*dSide)).eqTrans
      ((congrMul (pw_succ two v) (.eqRefl dSide)).eqTrans (by unfold unit; ipra_ring))
  have rightPay := le_congr (.eqRefl _) rightEq (le_refl (one*(Q*dSide)))
  have right' := distance_radius_mono _ _ _ _ _ _ (unit_positive v) ratio rightPay right
  have joined := distance_triangle_same _ _ _ _ _ _ ratio right' avg'
  exact normalize_contour_distance t z (quotientSample K y h q ordinal J r S H U)
    (sampledAverage s y h q ordinal) (num 3*dSide+aSide*Q) (Q*dSide) ratio target
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) joined)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportEulerAverage
