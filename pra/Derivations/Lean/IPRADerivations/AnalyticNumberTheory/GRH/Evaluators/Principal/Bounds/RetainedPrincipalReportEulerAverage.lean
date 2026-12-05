import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedPrincipalFiniteEulerSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalReportRightBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPrincipalMixedPerronAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronComputedCutoffRows

/-! The principal sampled average on the literal marked report rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportEulerAverage

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinFullTurnName (fullTurnName)
open ComplexQuarticDyadicTail (dyadic)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianExponentialReference (unit_monotone)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength binary_length_correct)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalRightCorrectedFold (principalRightFold principal_right_fold_corrected_contour)
open PrincipalRightRefinedBareEulerRow (refinedRowDenominator refinedRowNumerator refined_row_denominator_positive)
open PrincipalRightRefinedBareEulerWindow (mixedRows mixedWindow returned_mixed_window_against_bare subst_mixedRows)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive)
open RetainedHorizontalMarkSearch (findMark)
open RetainedPerronCommonClosureMesh (commonClosureRefinement)
open RetainedPerronCommonCutoffClocks (commonRefinementBudgetAtHeight commonTurnPrecision)
open RetainedPerronComputedCutoffRows
  (computed_cutoff_rows_at_height_with_clocks refined_window_geometry_at_height_with_refinement)
open RetainedPerronMixedPayments
  (closingWindingIndex cutoffSideBudget cutoffUniformBudget precisionCost refinedBudgetDenominator)
open RetainedPerronMixedRowError (phase_error_denominator_positive)
open RetainedPerronOuterSideCaps (outerSideRadius)
open RetainedPerronTurnNormalization (normalizeContour normalize_contour_residue_distance_six)
open RetainedPrimePowerEulerName (clock shell)
open RetainedPrincipalCircleCap (actual_principal_mark)
open RetainedPrincipalFiniteEulerSchedule (observation sampleClock mixed_euler_schedule report_ramp_covered)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedPrincipalMixedPerronAverage
  (mixed_window_against_sampled_average sampled_average_canonical sampledAverage)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (heightNumerator meshDenominator)
open RetainedReportEulerStage (principalDifferenceDenominator)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourValueTransfer (weightNumerator weightDenominator weight_denominator_positive weightedWindow)
open RetainedRightPerronSmoothedAverage (scalar_mixed_rows_from_cutoffs)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)
open RetainedSelectedSignedRectangleClock (selected_height_interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cutoff precision for the two principal Perron rows. -/
def reportPerronPrecision (v q y H : PTm n) : PTm n :=
  let h := reportHT y
  let J := reportJT q y
  let s := observation q J
  let G := two*shell s
  succ (binaryLength
    (precisionCost s (phaseBudget y h) (succ J) v+(num 12*pw (num 3) (G*outerSideRadius J H)+num 46)))

/-- The error numerator and positive denominator of the normalized
principal report comparison, on the supplied common closure grid. -/
def reportAverageRadius (v n₀ y q H F : PTm n) : PTm n × PTm n :=
  let h := reportHT y
  let J := reportJT q y
  let L := reportLT n₀
  let R := principalRoots q J L
  let N := reportLeftDivisions R J y h
  let M := reportHeightDivisions R
  let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
  let S₀ := meshDenominator N M
  let U₀ := heightNumerator J N M b
  let s := observation q J
  let X := dyadic (shell s)
  let W := closingWindingIndex s v
  let p := reportPerronPrecision v q y H
  let A := commonClosureRefinement J J S₀ U₀ F
  let S := A*S₀
  let U := A*U₀
  let T := principalDifferenceDenominator q J
  let Y := unit (shell s)
  let P := sampleClock q J L
  let X₀ := succ (pred X)
  let f := refinedBudgetDenominator s p h W
  let a := cutoffSideBudget (y+h)+cutoffSideBudget y
  let e := cutoffUniformBudget (y+h) X (succ J) W s p h+cutoffUniformBudget y X (succ J) W s p h
  let C := (two*U)*(weightNumerator y h*num 4)
  let I := weightDenominator h S*unit (clock s)
  let d := h*J
  let aAvg := (binaryLength X*a)*(f*I)+(binaryLength X*(e*I+C*f))*pred X*d
  let dAvg := d*(f*I)
  let aSplit := (two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)
  let dSplit := num 6*h*unit (succ (reportSplitStage q J L))
  let aEuler := (two*U)*(weightNumerator y h*refinedRowNumerator q J L T X₀ P Y)
  let dEuler := weightDenominator h S*refinedRowDenominator q J L T X₀ P Y
  let aRight := aSplit*dEuler+aEuler*dSplit
  let dRight := dSplit*dEuler
  (aRight*dAvg+aAvg*dRight, num 6*(dRight*dAvg))

/-- Both Perron cutoffs are computed at the actual principal marked height. The returned-root
right edge uses exactly the same row weights and ordinates as the sampled principal average. -/
theorem normalized_principal_report_right_and_average (v n₀ y q H K F t z : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hq : Γ ⊢[PRAAx] le one q)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) :
    let h := reportHT y
    let J := reportJT q y
    let L := reportLT n₀
    let R := principalRoots q J L
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M b
    let s := observation q J
    let X := dyadic (shell s)
    let G := two*shell s
    let W := closingWindingIndex s v
    let p := reportPerronPrecision v q y H
    let A := commonClosureRefinement J J S₀ U₀ F
    let S := A*S₀
    let U := A*U₀
    let T := principalDifferenceDenominator q J
    let Y := unit (shell s)
    let P := sampleClock q J L
    let X₀ := succ (pred X)
    let f := refinedBudgetDenominator s p h W
    let a := cutoffSideBudget (y+h)+cutoffSideBudget y
    let e := cutoffUniformBudget (y+h) X (succ J) W s p h+cutoffUniformBudget y X (succ J) W s p h
    let C := (two*U)*(weightNumerator y h*num 4)
    let I := weightDenominator h S*unit (clock s)
    let d := h*J
    let aAvg := (binaryLength X*a)*(f*I)+(binaryLength X*(e*I+C*f))*pred X*d
    let dAvg := d*(f*I)
    let aSplit := (two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)
    let dSplit := num 6*h*unit (succ (reportSplitStage q J L))
    let aEuler := (two*U)*(weightNumerator y h*refinedRowNumerator q J L T X₀ P Y)
    let dEuler := weightDenominator h S*refinedRowDenominator q J L T X₀ P Y
    let aRight := aSplit*dEuler+aEuler*dSplit
    let dRight := dSplit*dEuler
    (Γ ⊢[PRAAx] le p K) →
    (Γ ⊢[PRAAx] le (commonRefinementBudgetAtHeight p y h G J J S₀ U₀ H W X) F) →
    (Γ ⊢[PRAAx] le (commonTurnPrecision p y h G J J S₀ H W X) t) →
    (Γ ⊢[PRAAx] le one (num 6*(dRight*dAvg)) ⋏
      distanceBounded (normalizeContour t z (principalRightFold K y h q J L S H U))
      (sampledAverage q P y h) (aRight*dAvg+aAvg*dRight) (num 6*(dRight*dAvg))) := by
  intro h J L R N M b S₀ U₀ s X G W p A S U T Y P X₀ f a e C I d aAvg dAvg
    aSplit dSplit aEuler dEuler aRight dRight hK hF ht
  let Z := ap2 fullTurnName t z
  let target := sampledAverage q P y h
  let right := principalRightFold K y h q J L S H U
  let side := num 12*pw (num 3) (G*outerSideRadius J H)+num 46
  let cost := precisionCost s (phaseBudget y h) (succ J) v
  have hy₁ := le_trans (Common.one_le_succ (Γ := Γ) (num 99)) hy
  have hh := (report_smoothing_guards y hy).andE₁
  have hL := report_length_paid n₀ hn₀
  have hJ : Γ ⊢[PRAAx] le two J := by
    unfold J reportJT
    exact le_trans (le_of_eq_add (d := num 8) (by ipra_ring))
      (le_trans (le_add_left (num 10) h) (le_add_right _ _))
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hM := height_mesh_positive (Γ := Γ) R
  have hS₀ : Γ ⊢[PRAAx] le one S₀ := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have hb := (actual_principal_mark q J L hq hL).andE₁
  have band : Γ ⊢[PRAAx] le (S₀*J) U₀ ⋏ le U₀ (S₀*succ J) := selected_height_interval J N M b hb
  have height : Γ ⊢[PRAAx] le U₀ (S₀*H) := le_trans band.andE₂ (mul_le_mul_left S₀ hWin)
  have geom := refined_window_geometry_at_height_with_refinement s p y h G J J S₀ U₀ H W F hS₀ height hF
  have hx : Γ ⊢[PRAAx] le (y+h) X := report_ramp_covered q y hq
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ hh (le_trans Common.one_le_two hJ)
  have hw : Γ ⊢[PRAAx] le one W := Common.one_le_succ _
  have hp : Γ ⊢[PRAAx] le one p := Common.one_le_succ _
  have paid : Γ ⊢[PRAAx] le (cost+side) (unit p) :=
    le_trans (binary_length_correct (cost+side)).andE₁ (unit_monotone (le_succ_self _))
  have prec := le_trans (le_add_left side cost) paid
  have hf : Γ ⊢[PRAAx] le one f := positive_product _ _
    (positive_product _ _ hh (positive_product _ _ hw (unit_positive p)))
    (phase_error_denominator_positive s p h hh)
  have cut (upper : Bool) :=
    computed_cutoff_rows_at_height_with_clocks K s p y h G J J S₀ U₀ H (succ J) W z F t upper
      hp hy₁ hx (le_refl X) hJ hS₀ hh band.andE₁ band.andE₂ height band.andE₂ hw hK prec hF ht
  have rows := scalar_mixed_rows_from_cutoffs K s y h S H U Z
    (cutoffSideBudget (y+h)) (cutoffSideBudget y) d
    (cutoffUniformBudget (y+h) X (succ J) W s p h) (cutoffUniformBudget y X (succ J) W s p h) f
    geom.andE₂ hh hd hf (cut true) (cut false)
  have schedule := mixed_euler_schedule q J L hq hL
  have x₀ : Γ ⊢[PRAAx] X ≐ X₀ := Common.pos_of_one_le schedule.andE₂.andE₁
  have hT := schedule.andE₁
  have hCut := schedule.andE₂.andE₂.andE₁
  have hBits := schedule.andE₂.andE₂.andE₂.andE₁
  have hP := schedule.andE₂.andE₂.andE₂.andE₂.andE₁
  have hClock := schedule.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hY := schedule.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hYY := schedule.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have size : Γ ⊢[PRAAx] binaryLength X₀ ≐ binaryLength X := by
    ipra_congr (binaryLength (var 0) : PTm 1) with [x₀.eqSymm] using [GaussianRootSchedule.subst_binaryLength]
  have table : Γ ⊢[PRAAx] mixedRows q S H T X₀ P ≐ mixedRows q S H T X P := by
    ipra_congr (mixedRows (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl q,.eqRefl S,.eqRefl H,.eqRefl T,x₀.eqSymm,.eqRefl P] using [subst_mixedRows]
  have exactWindow : Γ ⊢[PRAAx] mixedWindow K y h q S H U T X₀ P ≐ mixedWindow K y h q S H U T X P := by
    unfold mixedWindow
    ipra_congr (weightedWindow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [.eqRefl K,.eqRefl y,.eqRefl h,.eqRefl S,.eqRefl H,.eqRefl U,table]
      using [weightedWindow,GaussianRationalFiniteSum.subst_sum,GaussianRationalSumSegments.subst_segment,
        RetainedRightContourRootSum.subst_weightRows,two,PTm.subst_succ,PTm.subst_zero]
  have raw := returned_mixed_window_against_bare K y h q J L S H U T (pred X) P Y
    hy₁ hh hq hL geom.andE₁ hT geom.andE₂ hH
    (le_congr x₀ (.eqRefl _) hCut) (le_congr size.eqSymm (.eqRefl _) hBits) hP hY
    (le_congr (.eqRefl _) (hYY.eqTrans x₀) (le_refl (Y*Y)))
  have fold := principal_right_fold_corrected_contour K y h q J L S H U hq hL geom.andE₁ hH geom.andE₂
  have edge : Γ ⊢[PRAAx] distanceBounded right (mixedWindow K y h q S H U T X P) aRight dRight :=
    distance_congr fold.eqSymm exactWindow (.eqRefl _) (.eqRefl _) raw
  have avg := mixed_window_against_sampled_average K s y h q S H U T P Z a d e f
    hy₁ hh geom.andE₁ geom.andE₂ hClock hd hf hx rows
  have hWeight := weight_denominator_positive h S hh geom.andE₁
  have hI : Γ ⊢[PRAAx] le one I := positive_product _ _ hWeight (unit_positive (clock s))
  have hAvg : Γ ⊢[PRAAx] le one dAvg := positive_product _ _ hd (positive_product _ _ hf hI)
  have hEuler : Γ ⊢[PRAAx] le one dEuler :=
    positive_product _ _ hWeight (refined_row_denominator_positive q J L T X₀ P Y hT (Common.one_le_succ _) hY)
  have hSplit : Γ ⊢[PRAAx] le one dSplit :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive _)
  have hRight : Γ ⊢[PRAAx] le one dRight := positive_product _ _ hSplit hEuler
  have joined := distance_triangle _ _ _ aRight dRight aAvg dAvg hRight hAvg edge avg
  have sign : Γ ⊢[PRAAx] qmul (qnegative Z) target ≐ qmul (qnegative target) Z :=
    (negative_product Z target).eqSymm.eqTrans
      ((negative_congr (qmul_commutative Z target)).eqTrans (negative_product target Z))
  have normalized := normalize_contour_residue_distance_six t z right (qnegative target) _ _
    (positive_product _ _ hRight hAvg) (distance_congr (.eqRefl _) sign (.eqRefl _) (.eqRefl _) joined)
  exact .andI (positive_product _ _ (Common.one_le_succ (num 5)) (positive_product _ _ hRight hAvg))
    (distance_congr (.eqRefl _) (negative_involution target (sampled_average_canonical q P y h))
      (.eqRefl _) (.eqRefl _) normalized)

/-- Compare the returned-root right edge and sampled principal average on
the same refined grid. -/
theorem normalized_principal_report_right_against_average (v n₀ y q H K F t z : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hq : Γ ⊢[PRAAx] le one q)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) :
    let h := reportHT y
    let J := reportJT q y
    let L := reportLT n₀
    let R := principalRoots q J L
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M b
    let s := observation q J
    let X := dyadic (shell s)
    let G := two*shell s
    let W := closingWindingIndex s v
    let p := reportPerronPrecision v q y H
    let A := commonClosureRefinement J J S₀ U₀ F
    let S := A*S₀
    let U := A*U₀
    let P := sampleClock q J L
    (Γ ⊢[PRAAx] le p K) →
    (Γ ⊢[PRAAx] le (commonRefinementBudgetAtHeight p y h G J J S₀ U₀ H W X) F) →
    (Γ ⊢[PRAAx] le (commonTurnPrecision p y h G J J S₀ H W X) t) →
    (Γ ⊢[PRAAx] distanceBounded (normalizeContour t z (principalRightFold K y h q J L S H U))
      (sampledAverage q P y h) (reportAverageRadius v n₀ y q H F).1 (reportAverageRadius v n₀ y q H F).2) := by
  intro h J L R N M b S₀ U₀ s X G W p A S U P hK hF ht
  exact (normalized_principal_report_right_and_average v n₀ y q H K F t z
    hn₀ hy hq hWin hH hK hF ht).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportEulerAverage
