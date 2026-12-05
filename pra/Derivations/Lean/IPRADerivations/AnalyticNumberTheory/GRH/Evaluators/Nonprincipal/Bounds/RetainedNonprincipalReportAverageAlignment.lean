import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalMarkedResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedReportContourSideBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedReportEulerSideBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalReportEulerAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedReportEulerStage

/-! Compare the sampled nonprincipal average to the signed contour formula
on the original marked report rectangle. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportAverageAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterMachinFullTurnName (fullTurnName)
open ComplexQuarticDyadicTail (dyadic)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianNamedDifference (difference_distance)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical positive_product qmul qzero)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_negative bounded_product bounded_sum)
open GaussianRationalSumSegments (subst_segment)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qzero_add)
open GaussianReconstructionRoots (distance_triangle distance_zero_iff norm_from_distance)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (block count)
open NonprincipalReportGridAcceptance (nonprincipalAt)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalTaylorPrescribedBudget (majorantBits)
open QuarticTaylorBudgets (strictBinaryLength_positive)
open RetainedComputedMarkedResidual (computed_report_residual_at_weight_height)
open RetainedContourGuardScaling (height_guard_scale)
open RetainedCrossedRootNativeBudget (nativeRootNorm rounded_native_root_radius)
open RetainedCrossedRootReportScale (report_smoothing_guards report_dyadic_guards)
open RetainedHorizontalContourClearance (horizontal_fold_of_clearance)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive marked_height_guards safety_positive)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedHorizontalReportFoldBound (markedEdge nonprincipal_marked_horizontal_bound)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftGeneratedReportBound (report_height_positive)
open RetainedLeftNonprincipalBinCount (computed_nonprincipal_left_mark)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftReportQuotientBound (report_split_stage_paid nonprincipal_prescribed_report_quotient_bound)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget weightedChargeMass)
open RetainedNonprincipalCircleCap (actual_nonprincipal_mark)
open RetainedNonprincipalMarkedResidue
  (residueReportDenominator residue_report_denominator_positive marked_residue_at_refined_clock)
open RetainedReportContourSideBudget (report_contour_side_paid)
open RetainedReportEulerSideBudget (perron_side_paid_at_report)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedNonprincipalReportEulerAverage (normalized_report_right_against_average)
open RetainedPerronCommonClosureMesh (commonClosureRefinement common_refinement_for_root_mesh)
open RetainedPerronCommonCutoffClocks
  (commonRefinementBudgetAtHeight commonTurnPrecision common_refinement_budget_at_height_positive)
open RetainedPerronMixedPayments (closingWindingIndex coefficientCap cutoffSideBudget precisionCost)
open RetainedPerronOuterSideCaps (outerSideRadius)
open RetainedPerronTurnNormalization (full_turn_lower_six normalizeContour normalize_contour_residue_formula)
open RetainedPrimePowerEulerName (shell)
open RetainedRadiusMark (radiusMark)
open RetainedReportEulerStage (original_report_pays_euler)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourIntegration (quotientSample)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourRootSum (foldData quotientFold subst_queryRows subst_weightRows)
open RetainedRightContourValueTransfer (valueClock)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open RetainedRightReturnedEulerQuotient (comparisonStage)
open RetainedRightScheduledEulerQuotient (observationPrecision)
open RetainedRootPhaseSchedule (clock refinement_positive)
open RetainedScheduledContourResidual (precisionDenominator)
open RetainedScheduledOccurrenceContour (kernelPrecision meshFactor sampleClockAt)
open RetainedSelectedHeightClearance (height_guard_congr)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSelectedSignedContour (horizontalSample)
open RetainedSignedGaussianResidual (residues value)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedUniformRootPhaseCaps (capOfRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst foldData
ipra_subst quotientFold [subst_foldData]
ipra_subst buffer
ipra_subst quotientSample [two, subst_quotientFold, subst_queryRows, subst_weightRows, subst_segment, subst_buffer]

/-- The common right edge and the other three edges of the actual report rectangle. -/
structure ReportContour (n : ℕ) where
  observation : PTm n
  splitHeight : PTm n
  splitStage : PTm n
  denominator : PTm n
  leftNumerator : PTm n
  heightNumerator : PTm n
  rowClock : PTm n
  turnClock : PTm n

universe u

private def withReportContour {α : Sort u} (v n₀ y q o H D : PTm n) (use : ReportContour n → α) : α :=
  let h := reportHT y
  let J := reportJT q y
  let r := reportSplitStage q J (reportLT n₀)
  let R := nonprincipalRoots q o J r
  let N := reportLeftDivisions R J y h
  let M := reportHeightDivisions R
  let lo := computedBinTable J R false
  let hi := computedBinTable J R true
  let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
    (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
  let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
  let S := meshDenominator N M
  let L := leftNumerator N M a
  let U := heightNumerator J N M b
  let s := observationPrecision (succ (valueClock v y h H)) q J
  let X := dyadic (shell s)
  let G := two*shell s
  let T := closingWindingIndex s v
  let pEuler := succ (binaryLength
    (precisionCost s (phaseBudget y h) (succ J) v+(num 12*pw (num 3) (G*outerSideRadius J H)+num 46)))
  let C := capOfRoots y h J S U R
  let V := precisionDenominator R D
  let Q := commonDenominator R
  let B := binaryLength (y+h)
  let p := kernelPrecision C y h (safetyDenominator R+Q) H V
  let F := commonRefinementBudgetAtHeight pEuler y h G J J S U H T X
  let P := meshFactor C p B H J y h V R
  let F' := commonClosureRefinement J J S U (F*P)
  let A := F'*Q
  let K := pEuler+sampleClockAt C p B H J y h V R S F'+(num 6+num 6*reportLT n₀)
  let t := commonTurnPrecision pEuler y h G J J S H T X+clock C V
  use ⟨s,J,r,A*S,A*L,A*U,K,t⟩

/-- The actual report marks and a common finite mesh and row and turn clocks. -/
def reportContour (v n₀ y q o H D : PTm n) : ReportContour n :=
  withReportContour v n₀ y q o H D id

private def averageDenominator (v q y : PTm n) : PTm n :=
  unit (succ v)*(num 64*(reportHT y*reportJT q y))

private def averageNumerator (v q y observation : PTm n) : PTm n :=
  num 3*(num 64*(reportHT y*reportJT q y))+
    coefficientCap observation*(cutoffSideBudget (y+reportHT y)+cutoffSideBudget y)*unit (succ v)

/-- The original signed residual and sampled average compare at the same
computed nonprincipal marks, physical mesh, right window, and clocks. -/
theorem computed_report_right_and_residual (v n₀ y q o H D z : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hD : Γ ⊢[PRAAx] le one D)
    (stage : let J := reportJT q y
      Γ ⊢[PRAAx] le (comparisonStage (valueClock v y (reportHT y) H) q J)
        (succ (reportSplitStage q J (reportLT n₀)))) :
    let h := reportHT y
    let c := reportContour v n₀ y q o H D
    Γ ⊢[PRAAx] distanceBounded
      (value (c.turnClock+num 3) c.rowClock y h q o c.splitHeight c.splitStage H
        c.denominator c.leftNumerator c.heightNumerator) qzero one D ⋏
    distanceBounded (normalizeContour c.turnClock z
      (quotientSample c.rowClock y h q o c.splitHeight c.splitStage c.denominator H c.heightNumerator))
      (sampledAverage c.observation y h q o)
      (averageNumerator v q y c.observation) (averageDenominator v q y) := by
  change withReportContour v n₀ y q o H D (fun c =>
    Γ ⊢[PRAAx] distanceBounded
      (value (c.turnClock+num 3) c.rowClock y (reportHT y) q o c.splitHeight c.splitStage H
        c.denominator c.leftNumerator c.heightNumerator) qzero one D ⋏
    distanceBounded (normalizeContour c.turnClock z
      (quotientSample c.rowClock y (reportHT y) q o c.splitHeight c.splitStage c.denominator H c.heightNumerator))
      (sampledAverage c.observation y (reportHT y) q o)
      (averageNumerator v q y c.observation) (averageDenominator v q y))
  unfold withReportContour
  intro h J r R N M lo hi a b S L U s X G T pEuler C V Q B p F P F' A K t
  have hy₁ : Γ ⊢[PRAAx] le one y := le_trans (Common.one_le_succ (num 99)) hy
  have hh := (report_smoothing_guards y hy).andE₁
  have hJ := report_height_positive (Γ := Γ) q y
  have hk := report_split_stage_paid q J (reportLT n₀) hq (strictBinaryLength_positive (two*n₀))
  have budget : Γ ⊢[PRAAx] le one F :=
    common_refinement_budget_at_height_positive pEuler y h G J J S U H T X
      (unit_positive (two*shell s))
  have mesh : Γ ⊢[PRAAx] le one P := refinement_positive _ _ _ _ _ _
  have alignment := common_refinement_for_root_mesh J J S U F P Q budget mesh (common_denominator_positive R)
  have residual := computed_report_residual_at_weight_height y h q o J r H h D F' K t z
    hy₁ hh hq ho hJ hWin hH hk hD alignment.andE₂.andE₁
    (le_trans (le_add_left _ _) (le_add_right _ _)) (le_add_left _ _)
  have right := normalized_report_right_against_average v n₀ y q o H K ((F*P)*Q) t z
    hy hq ho hWin hH stage (le_trans (le_add_right _ _) (le_add_right _ _)) alignment.andE₁ (le_add_right _ _)
  let A' := commonClosureRefinement J J S U ((F*P)*Q)
  have edge : Γ ⊢[PRAAx] quotientSample K y h q o J r (A'*S) H (A'*U) ≐
      quotientSample K y h q o J r (A*S) H (A*U) := by
    ipra_congr (quotientSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl K, .eqRefl y, .eqRefl h, .eqRefl q, .eqRefl o, .eqRefl J, .eqRefl r,
        congrMul alignment.andE₂.andE₂ (.eqRefl S), .eqRefl H, congrMul alignment.andE₂.andE₂ (.eqRefl U)]
  have normalized : Γ ⊢[PRAAx] normalizeContour t z (quotientSample K y h q o J r (A'*S) H (A'*U)) ≐
      normalizeContour t z (quotientSample K y h q o J r (A*S) H (A*U)) :=
    qmul_congr (.eqRefl _) (negative_congr edge)
  exact .andI residual.andE₂.andE₂.andE₂.andE₂
    (distance_congr normalized (.eqRefl _) (.eqRefl _) (.eqRefl _) right)

private def signedSideFold (c : ReportContour n) (y h q o : PTm n) : PTm n :=
  let bottom := horizontalSample c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator zero c.heightNumerator
  let top := horizontalSample c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator c.heightNumerator zero
  let left := RetainedLeftContourFold.quotientSample c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator c.heightNumerator
  qsub (qsub bottom top) left

/-- The signed report contour after division by the sampled full turn. -/
def signedResidueSum (c : ReportContour n) (z y h q o : PTm n) : PTm n :=
  let rs := residues c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator c.heightNumerator
  qsub (qmul (reciprocal (ap2 fullTurnName c.turnClock z)) (signedSideFold c y h q o)) rs

/-- The fixed-report smoothed average is given by the signed contour
formula to the sum of the residual and finite right-edge errors. -/
theorem computed_report_average_against_signed_residues (v n₀ y q o H D z : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hD : Γ ⊢[PRAAx] le one D)
    (stage : let J := reportJT q y
      Γ ⊢[PRAAx] le (comparisonStage (valueClock v y (reportHT y) H) q J)
        (succ (reportSplitStage q J (reportLT n₀)))) :
    let h := reportHT y
    let c := reportContour v n₀ y q o H D
    let E := averageNumerator v q y c.observation
    let F := averageDenominator v q y
    Γ ⊢[PRAAx] distanceBounded (sampledAverage c.observation y h q o)
      (signedResidueSum c z y h q o) (E*D+one*F) (F*D) := by
  intro h c E F
  let bottom := horizontalSample c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator zero c.heightNumerator
  let top := horizontalSample c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator c.heightNumerator zero
  let left := RetainedLeftContourFold.quotientSample c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator c.heightNumerator
  let rs := residues c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator c.heightNumerator
  let right := quotientSample c.rowClock y h q o c.splitHeight c.splitStage c.denominator H c.heightNumerator
  have hR : Γ ⊢[PRAAx] canonical rs := by
    unfold rs residues RetainedRectangleResidueSampling.residueFold
    exact sum_canonical _ _ _
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _ (unit_positive (succ v))
    (positive_product _ _ (Common.one_le_succ (num 63))
      (positive_product _ _ (report_smoothing_guards y hy).andE₁ (report_height_positive q y)))
  have joined := computed_report_right_and_residual v n₀ y q o H D z hy hq ho hWin hH hD stage
  have form : Γ ⊢[PRAAx] distanceBounded (normalizeContour c.turnClock z right)
      (signedResidueSum c z y h q o) one D :=
    normalize_contour_residue_formula c.turnClock z bottom top right left rs one D hD hR joined.andE₁
  exact distance_triangle _ _ _ _ _ _ _ hF hD
    (distance_symmetric _ _ _ _ hF joined.andE₂) form


private def leftDenominator (k q y : PTm n) : PTm n :=
  chargeDenominator*(unit k*weightDenominator (reportJT q y))

private def leftNumeratorBudget (k q y : PTm n) : PTm n :=
  let W := weightedChargeMass chargeBody (reportJT q y) (reportHT y) q
  ceilingNumerator k y*(num 2301*(W+W))

private theorem left_denominator_positive (k q y : PTm n) :
    Γ ⊢[PRAAx] le one (leftDenominator k q y) :=
  positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive (reportJT q y)))

/-- The combined horizontal allocation and left quotient budget on the
same actual common report mesh used in the Perron estimate. -/
private theorem report_signed_sides_bounded (k v n₀ y q o H D : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let c := reportContour v n₀ y q o H D
    let E := leftDenominator k q y
    let B := leftNumeratorBudget k q y
    Γ ⊢[PRAAx] bounded (signedSideFold c y (reportHT y) q o) (num 6*E+B*num 8) (num 8*E) := by
  change withReportContour v n₀ y q o H D (fun c =>
    Γ ⊢[PRAAx] bounded (signedSideFold c y (reportHT y) q o)
      (num 6*leftDenominator k q y+leftNumeratorBudget k q y*num 8) (num 8*leftDenominator k q y))
  unfold withReportContour
  intro h J r R N M lo hi a b S L U s X G T pEuler C V Q Pbits p F P F' A K t
  let E := leftDenominator k q y
  let B := leftNumeratorBudget k q y
  let Z := horizontalSample K y h q o J r (A*S) (A*L) zero (A*U)
  let Y := horizontalSample K y h q o J r (A*S) (A*L) (A*U) zero
  let W := RetainedLeftContourFold.quotientSample K y h q o J r (A*S) (A*L) (A*U)
  let G' := safetyDenominator R
  have hy₁ : Γ ⊢[PRAAx] le one y := le_trans (Common.one_le_succ (num 99)) hy
  have hh := (report_smoothing_guards y hy).andE₁
  have hk := report_split_stage_paid q J (reportLT n₀) hq (strictBinaryLength_positive (two*n₀))
  have budget : Γ ⊢[PRAAx] le one F :=
    common_refinement_budget_at_height_positive pEuler y h G J J S U H T X
      (unit_positive (two*shell s))
  have mesh : Γ ⊢[PRAAx] le one P := refinement_positive _ _ _ _ _ _
  have alignment := common_refinement_for_root_mesh J J S U F P Q budget mesh (common_denominator_positive R)
  have hA : Γ ⊢[PRAAx] le one A :=
    positive_product _ _ (le_trans mesh alignment.andE₂.andE₁) (common_denominator_positive R)
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hS : Γ ⊢[PRAAx] le one (A*S) := positive_product _ _ hA
    (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R))
  have hG := safety_positive (Γ := Γ) R
  have success := split_success q o J r hq ho hk
  have ha := (computed_nonprincipal_left_mark q o J h r y h hq ho hk).andE₁
  have hb := (actual_nonprincipal_mark q o J r hq ho hk).andE₁
  have base := marked_height_guards q J R (radiusMark J R true) (radiusMark J R false) N hb
  have bottom := height_guard_congr R (A*S) (A*zero) (A*U) zero (A*U) G' (mul_zero A) (.eqRefl _)
    (height_guard_scale A R S zero U one G' base.andE₁)
  have top := height_guard_congr R (A*S) (A*U) (A*zero) (A*U) zero G' (.eqRefl _) (mul_zero A)
    (height_guard_scale A R S U zero one G' base.andE₂)
  have bRead : Γ ⊢[PRAAx] Z ≐ markedEdge K q y R N a A false :=
    horizontal_fold_of_clearance K y h q o J r (A*S) (A*L) zero (A*U) one G'
      hS (le_refl one) hG success bottom
  have tRead : Γ ⊢[PRAAx] Y ≐ markedEdge K q y R N a A true :=
    horizontal_fold_of_clearance K y h q o J r (A*S) (A*L) (A*U) zero one G'
      hS (le_refl one) hG success top
  have horizontal : Γ ⊢[PRAAx] bounded (qsub Z Y) (num 6) (num 8) :=
    bound_congr (qsub_congr bRead tRead).eqSymm (.eqRefl _) (.eqRefl _)
      (nonprincipal_marked_horizontal_bound K q o y r N a A hy₁ hh hq ho hk hA hN ha)
  have left : Γ ⊢[PRAAx] bounded W B E :=
    nonprincipal_prescribed_report_quotient_bound K k n₀ y q o b A
      hy hyn hq ho hA hb (le_add_left _ _)
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hE := left_denominator_positive (Γ := Γ) k q y
  exact bounded_sum (qsub Z Y) (qnegative W) (num 6) (num 8) B E h8 hE
    horizontal (bounded_negative W B E hE left)

/-- Compare the actual report smoothed average to the negative crossed
residues. The three side-bound payments use the very same mesh and are
divided by the lower bound six on the sampled turn. -/
theorem computed_report_average_against_residues (k v n₀ y q o H D z : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hD : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y))) :
    let h := reportHT y
    let c := reportContour v n₀ y q o H D
    let E := averageNumerator v q y c.observation*D+one*averageDenominator v q y
    let F := averageDenominator v q y*D
    let M := num 6*leftDenominator k q y+leftNumeratorBudget k q y*num 8
    let N := num 6*(num 8*leftDenominator k q y)
    Γ ⊢[PRAAx] distanceBounded (sampledAverage c.observation y h q o)
      (qnegative (residues c.rowClock y h q o c.splitHeight c.splitStage c.denominator
        c.leftNumerator c.heightNumerator)) (E*N+M*F) (F*N) := by
  intro h c E F M N
  let g := signedSideFold c y h q o
  let P := ap2 fullTurnName c.turnClock z
  let I := reciprocal P
  let rs := residues c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator c.heightNumerator
  let B := num 8*leftDenominator k q y
  have h6 : Γ ⊢[PRAAx] le one (num 6) := Common.one_le_succ (num 5)
  have hB : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (Common.one_le_succ (num 7)) (left_denominator_positive k q y)
  have hN : Γ ⊢[PRAAx] le one N := positive_product _ _ h6 hB
  have hF : Γ ⊢[PRAAx] le one F :=
    positive_product _ _ (positive_product _ _ (unit_positive (succ v))
      (positive_product _ _ (Common.one_le_succ (num 63))
        (positive_product _ _ (report_smoothing_guards y hy).andE₁ (report_height_positive q y)))) hD
  have norm : Γ ⊢[PRAAx] bounded (qmul I g) M N :=
    bound_congr (.eqRefl _) (one_mul M) (.eqRefl _)
      (bounded_product I g one (num 6) M B h6 hB
        (inverse_bound P (num 6) one h6 (le_refl one) (full_turn_lower_six c.turnClock z))
        (report_signed_sides_bounded k v n₀ y q o H D hy hyn hq ho))
  have shift := difference_distance (qmul I g) qzero rs rs M zero N hN
    ((distance_zero_iff _ _ _ hN).iffMpr norm) (distance_refl_zero rs N hN)
  have near : Γ ⊢[PRAAx] distanceBounded (signedResidueSum c z y h q o) (qnegative rs) M N :=
    distance_congr (.eqRefl _) (qzero_add _ (qnegative_canonical rs)) (add_zero M) (.eqRefl _) shift
  have stage := (original_report_pays_euler v n₀ q y H hn₀ hq hv hH).andE₁
  exact distance_triangle _ _ _ _ _ _ _ hF hN
    (computed_report_average_against_signed_residues v n₀ y q o H D z hy hq ho hWin hH hD stage) near

set_option maxHeartbeats 1000000 in
/-- The accepted original nonprincipal grid pays the native residue
bound on the joint closure mesh and at the actual Perron row clock. -/
theorem report_contour_native_residue (v n₀ y q o H D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (hcert : let A := entry (block q) o
      Γ ⊢[PRAAx] nonprincipalAt (sndT A) q (fstT A) n₀ y ≐ one) :
    let c := reportContour v n₀ y q o H (residueReportDenominator D n₀ y q o)
    Γ ⊢[PRAAx] nativeRootNorm
      (residues c.rowClock y (reportHT y) q o c.splitHeight c.splitStage
        c.denominator c.leftNumerator c.heightNumerator) y (reportLT n₀) := by
  let D' := residueReportDenominator D n₀ y q o
  change withReportContour v n₀ y q o H D' (fun c =>
    Γ ⊢[PRAAx] nativeRootNorm
      (residues c.rowClock y (reportHT y) q o c.splitHeight c.splitStage
        c.denominator c.leftNumerator c.heightNumerator) y (reportLT n₀))
  unfold withReportContour
  intro h J r R N M lo hi a b S L U s X G T pEuler C V Q B p F P F' A K t
  have budget : Γ ⊢[PRAAx] le one F :=
    common_refinement_budget_at_height_positive pEuler y h G J J S U H T X
      (unit_positive (two*shell s))
  have mesh : Γ ⊢[PRAAx] le one P := refinement_positive _ _ _ _ _ _
  have hQ : Γ ⊢[PRAAx] le one Q := common_denominator_positive R
  have align := common_refinement_for_root_mesh J J S U F P Q budget mesh hQ
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ (le_trans mesh align.andE₂.andE₁) hQ
  let K₀ := sampleClockAt C p B H J y h V R S F'
  have hp : Γ ⊢[PRAAx] le p K₀ :=
    le_trans (show Γ ⊢[PRAAx] le p (requiredClock p B (H+two) (A*S)) from le_add_right _ _)
      (le_add_right _ _)
  have hK : Γ ⊢[PRAAx] le p K :=
    le_trans hp (le_trans (le_add_left K₀ pEuler) (le_add_right _ _))
  exact marked_residue_at_refined_clock D n₀ y q o H A K hn₀ hy hyn hq hqn ho hA hcert hK

/-- The actual smoothed nonprincipal prime-power sample is small given
the original accepted grid, with its actual left and horizontal sides paid. -/
theorem certified_report_average_bound (v n₀ y q o H D z : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hcert : let A := entry (block q) o
      Γ ⊢[PRAAx] nonprincipalAt (sndT A) q (fstT A) n₀ y ≐ one) :
    let h := reportHT y
    let T := reportLT n₀
    let c := reportContour v n₀ y q o H (residueReportDenominator D n₀ y q o)
    Γ ⊢[PRAAx] bounded (sampledAverage c.observation y h q o)
      (num 5637*(succ (isqrt y)*(T*T))) one := by
  intro h T c
  let J := reportJT q y
  let k := succ T
  let a := succ (isqrt y)
  let g := a*(T*T)
  let D' := residueReportDenominator D n₀ y q o
  let Q := unit (succ v)
  let B := num 64*(h*J)
  let V := coefficientCap c.observation*(cutoffSideBudget (y+h)+cutoffSideBudget y)
  let E := (num 3*B+V*Q)*D'+one*(Q*B)
  let F := (Q*B)*D'
  let L := leftDenominator k q y
  let W := weightedChargeMass chargeBody J h q
  let L₁ := leftNumeratorBudget k q y
  let L₂ := ceilingNumerator k y*(num 2304*(W+W))
  let M := num 6*L+L₁*num 8
  let N := num 6*(num 8*L)
  let sample := sampledAverage c.observation y h q o
  let rs := residues c.rowClock y h q o c.splitHeight c.splitStage
    c.denominator c.leftNumerator c.heightNumerator
  have hD := residue_report_denominator_positive (Γ := Γ) D n₀ y q o
  have hh := (report_smoothing_guards y hy).andE₁
  have hB : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (Common.one_le_succ (num 63)) (positive_product _ _ hh (report_height_positive q y))
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _ (positive_product _ _ (unit_positive _) hB) hD
  have h6 : Γ ⊢[PRAAx] le one (num 6) := Common.one_le_succ (num 5)
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hL := left_denominator_positive (Γ := Γ) k q y
  have hN : Γ ⊢[PRAAx] le one N := positive_product _ _ h6 (positive_product _ _ h8 hL)
  have total : Γ ⊢[PRAAx] le one (F*N) := positive_product _ _ hF hN
  have hT := (report_dyadic_guards n₀ y hy hyn).andE₁
  have hg : Γ ⊢[PRAAx] le one g := positive_product _ _ (Common.one_le_succ (isqrt y))
    (positive_product _ _ hT hT)
  have hV : Γ ⊢[PRAAx] le V B := perron_side_paid_at_report v q y H hy hq hv hH
  have q₂ : Γ ⊢[PRAAx] le two Q :=
    le_congr (Common.pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two (Common.one_le_succ v))
  have three : Γ ⊢[PRAAx] le (num 3*B) (two*Q*B) :=
    mul_le_mul_right B (le_trans (le_of_eq_add (d := one) (by ipra_ring)) (mul_le_mul_left two q₂))
  have round : Γ ⊢[PRAAx] le (one*(Q*B)) F :=
    le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_right (Q*B) hD)
  have right : Γ ⊢[PRAAx] le E (num 4*F) :=
    le_congr (.eqRefl _) (by dsimp only [F]; ipra_ring)
      (add_le_add₂ (mul_le_mul_right D' (add_le_add₂ three (mul_le_mul_right Q hV))) round)
  have left : Γ ⊢[PRAAx] le L₁ L₂ :=
    mul_le_mul_left (ceilingNumerator k y)
      (mul_le_mul_right (W+W) (le_of_eq_add (d := num 3) (by ipra_ring)))
  have sixEight : Γ ⊢[PRAAx] le (num 6) (num 8) :=
    le_of_eq_add (d := two) (by ipra_ring)
  have sides : Γ ⊢[PRAAx] le M ((L+L₂)*num 8) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_right L sixEight) (mul_le_mul_right (num 8) left))
  have sideBudget : Γ ⊢[PRAAx] le (L+L₂) ((num 5310*g)*(num 6*L)) :=
    report_contour_side_paid q n₀ y J hn₀ hy hyn hq hqn
  have paidSides : Γ ⊢[PRAAx] le M ((num 5310*g)*N) :=
    le_trans sides (le_congr (.eqRefl _) (by dsimp only [N]; ipra_ring)
      (mul_le_mul_right (num 8) sideBudget))
  let R := num 4+num 5310*g
  have pay : Γ ⊢[PRAAx] le ((E*N+M*F)*one) (R*(F*N)) :=
    le_congr (Common.mul_one_right _).eqSymm (by dsimp only [R]; ipra_ring)
      (add_le_add₂ (mul_le_mul_right N right) (mul_le_mul_right F paidSides))
  have compare : Γ ⊢[PRAAx] distanceBounded sample (qnegative rs) R one :=
    distance_radius_mono _ _ _ _ _ _ total (le_refl one) pay
      (computed_report_average_against_residues k v n₀ y q o H D' z hn₀ hy hyn hq ho hWin hH hD hv)
  have native := report_contour_native_residue v n₀ y q o H D hn₀ hy hyn hq hqn ho hcert
  have root : Γ ⊢[PRAAx] bounded (qnegative rs) (num 323*g) one :=
    bound_congr (.eqRefl _) (by dsimp only [g,a]; ipra_ring) (.eqRefl _)
      (bounded_negative rs _ one (le_refl one) (rounded_native_root_radius rs y T native))
  have norm : Γ ⊢[PRAAx] bounded sample (R+num 323*g) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (one_mul one)
      (norm_from_distance _ _ _ _ _ _ (le_refl one) (le_refl one) compare root)
  have budget : Γ ⊢[PRAAx] le (R+num 323*g) (num 5637*g) := by
    dsimp only [R]
    ipra_le 4*sl hg
  exact bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm budget) norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportAverageAlignment
