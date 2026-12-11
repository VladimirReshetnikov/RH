import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalReportNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightReturnedEulerFold
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronComputedCutoffRows
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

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
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (canonical qadd_canonical qmul)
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
  have small : Γ ⊢[PRAAx] le (y+h) (pw (y+h) (num 3)) :=
    le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp (by ipra_pos) (by ipra_le!))
  have G : Γ ⊢[PRAAx] le (y+h) (phaseBudget y h) := le_trans small (le_add_right _ _)
  have grow : Γ ⊢[PRAAx] le (y+h) b := by
    ipra_le! with [G, mul_le_mul_right (phaseBudget y h) hH] using [b, weightNumerator]
  have logarithm : Γ ⊢[PRAAx] le b (unit (strictBinaryLength b)) :=
    le_trans (by ipra_le! with [Common.le_add_monus b one]) (binary_length_correct _).andE₁
  have exp : Γ ⊢[PRAAx] le (strictBinaryLength b) (two*shell s) := by
    ipra_le! using [s, observationPrecision, valueClock, shell]
  exact le_trans grow (le_trans logarithm (unit_monotone exp))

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
  have cost : Γ ⊢[PRAAx] le E (num 4*W) := by
    ipra_le! with [mul_le_mul_left (num 24*b) hWin] using [E, W, b, weightNumerator]
  have binary : Γ ⊢[PRAAx] le W (unit B) :=
    le_trans (by ipra_le! with [Common.le_add_monus W one]) (binary_length_correct _).andE₁
  have power : Γ ⊢[PRAAx] unit (B+two) ≐ num 4*unit B :=
    ((pw_add two B two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))).eqTrans (mul_comm _ _)
  have cover : Γ ⊢[PRAAx] le E (unit (B+two)) := by
    ipra_le! with [cost, mul_le_mul_left (num 4) binary, power]
  have length : Γ ⊢[PRAAx] le (binaryLength E) (B+two) :=
    (lt_or_le (B+two) (binaryLength E)).orE
      (.botE _ (.impE (binary_length_minimal E (B+two) Prf.hyp0) cover.wk)) Prf.hyp0
  have observation : Γ ⊢[PRAAx] le (v+binaryLength E) s :=
    le_trans (by ipra_le! with [length] using [B, W, valueClock]) (le_add_right _ _)
  have predX : Γ ⊢[PRAAx] le (pred X) X := by
    ipra_le! with [Common.pos_of_one_le (by ipra_metric_pos : Γ ⊢[PRAAx] le one X)]
  have scale : Γ ⊢[PRAAx] le (num 24*uniformMultiplier s v*(succ J)*b)
      (E*C*X*unit (v+two)) :=
    le_congr
      (by
        dsimp only [E,C,b,uniformMultiplier,X]
        ipra_ring)
      (by ipra_ring)
      (mul_le_mul_left (E*C) (Common.mul_le_mul predX (unit_monotone (by ipra_le!))))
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
  have hy₁ : Γ ⊢[PRAAx] le one y := by ipra_pos
  have hh := (report_smoothing_guards y hy).andE₁
  have hJ : Γ ⊢[PRAAx] le two J := by ipra_le! using [J, reportJT]
  have hH₁ : Γ ⊢[PRAAx] le one H := by ipra_pos
  have hS₀ : Γ ⊢[PRAAx] le one S₀ := by
    ipra_pos with [left_mesh_positive R J y h, height_mesh_positive R] using [S₀, meshDenominator]
  have stage550 := report_split_stage_paid q J (reportLT n₀) hq (strictBinaryLength_positive (two*n₀))
  have hb := (actual_nonprincipal_mark q ordinal J r hq ho stage550).andE₁
  have band := selected_height_interval J N M b hb
  have height : Γ ⊢[PRAAx] le U₀ (S₀*H) := le_trans band.andE₂ (mul_le_mul_left S₀ hWin)
  have geom := refined_window_geometry_at_height_with_refinement s p y h G J J S₀ U₀ H T F hS₀ height hF
  have hx := observation_covers_report_cutoff v y h q J H hy₁ hH₁
  have hd : Γ ⊢[PRAAx] le one d := by ipra_pos
  have hT : Γ ⊢[PRAAx] le one T := by ipra_pos
  have hp : Γ ⊢[PRAAx] le one p := by ipra_pos
  let cost := precisionCost s (phaseBudget y h) (succ J) v
  have paid : Γ ⊢[PRAAx] le (cost+side) (unit p) :=
    le_trans (binary_length_correct (cost+side)).andE₁ (unit_monotone (le_succ_self _))
  have prec := le_trans (le_add_left side cost) paid
  have tail : Γ ⊢[PRAAx] le (binaryLength cost) p :=
    (lt_or_le p (binaryLength cost)).orE
      (.botE _ (.impE (binary_length_minimal cost p Prf.hyp0) (le_trans (le_add_right cost side) paid).wk))
      Prf.hyp0
  have hf : Γ ⊢[PRAAx] le one f := by
    ipra_metric_pos with [phase_error_denominator_positive s p h hh] using [f, refinedBudgetDenominator]
  have ratio : Γ ⊢[PRAAx] le one (Q*dSide) := by ipra_metric_pos using [Q, dSide]
  have fixed := report_uniform_payment v p y h q J H hh hWin tail
  have phasePaid : Γ ⊢[PRAAx] le (aPhase*Q) dPhase :=
    le_congr
      (by
        dsimp only [aPhase,E,L,cutoffUniformBudget,refinedBudgetNumerator,
          RetainedPerronMixedPayments.windingBudget,RetainedPerronMixedPayments.phaseBudget,
          RetainedPerronMixedRowError.phaseErrorNumerator,phaseBudget,X]
        ipra_ring)
      (.eqRefl _) fixed
  have rows (upper : Bool) :=
    computed_cutoff_rows_at_height_with_clocks K s p y h G J J S₀ U₀ H (succ J) T z F t upper
      hp hy₁ hx (le_refl X) hJ hS₀ hh band.andE₁ band.andE₂ height band.andE₂ hT hK prec hF ht
  have avg : Γ ⊢[PRAAx] distanceBounded (RetainedRightPerronSeparation.primePowerPerronFold K s y h q ordinal S H U)
      (qmul (qnegative Z) (sampledAverage s y h q ordinal)) (aSide*dPhase+aPhase*dSide) (dSide*dPhase) :=
    prime_power_perron_average_mixed_error K s y h q ordinal S H U Z a d (E+L) f hq ho hh hd hf hx
      (scalar_mixed_rows_from_cutoffs K s y h S H U Z
        (cutoffSideBudget (y+h)) (cutoffSideBudget y) d E L f geom.andE₂ hh hd hf (rows true) (rows false))
  have right : Γ ⊢[PRAAx] distanceBounded (quotientSample K y h q ordinal J r S H U)
      (signedEulerWindow K s y h q ordinal S H U) one (unit v) :=
    returned_euler_window_error v K y h q ordinal J r S H U hy₁ hh hq ho
      geom.andE₁ hH geom.andE₂ (split_success q ordinal J r hq ho stage550) stage
  have target : Γ ⊢[PRAAx] canonical (sampledAverage s y h q ordinal) := by
    unfold sampledAverage RetainedPrimeAverageUnsmoothing.smoothed
    exact qadd_canonical _ _
  have avg' : Γ ⊢[PRAAx] distanceBounded (signedEulerWindow K s y h q ordinal S H U)
      (qmul (qnegative Z) (sampledAverage s y h q ordinal)) (dSide+aSide*Q) (Q*dSide) := by
    ipra_radius_mono avg with [euler_window_prime_power_fold K s y h q ordinal S H U geom.andE₂,
      mul_le_mul_right (dSide*dSide) phasePaid]
  have right' : Γ ⊢[PRAAx] distanceBounded (quotientSample K y h q ordinal J r S H U)
      (signedEulerWindow K s y h q ordinal S H U) (two*dSide) (Q*dSide) := by
    ipra_radius_mono right with [(pw_succ two v : Γ ⊢[PRAAx] Q ≐ unit v*two)]
  have joined : Γ ⊢[PRAAx] distanceBounded (quotientSample K y h q ordinal J r S H U)
      (qmul (qnegative Z) (sampledAverage s y h q ordinal)) (num 3*dSide+aSide*Q) (Q*dSide) := by
    ipra_metric_chain [right', avg']
  exact normalize_contour_distance t z (quotientSample K y h q ordinal J r S H U)
    (sampledAverage s y h q ordinal) (num 3*dSide+aSide*Q) (Q*dSide) ratio target joined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportEulerAverage
