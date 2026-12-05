import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalReportRightBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportFoldBound

/-! Pay the horizontal folds in the nonprincipal right-edge comparison at both
original report cutoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportResidue

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinPhaseAlgebra (twiceImaginary)
open CharacterPiObservation (piSample)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul qmul_canonical qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianReconstructionRoots (distance_triangle distance_zero_iff)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open QuarticTaylorBudgets (strictBinaryLength_positive)
open RetainedComputedMarkedResidual (computed_report_residual_weight_height)
open RetainedContourGuardScaling (height_guard_scale)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedHorizontalContourClearance (horizontal_fold_of_clearance)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive marked_height_guards safety_positive)
open RetainedHorizontalReportFoldBound (markedEdge nonprincipal_marked_horizontal_bound)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftGeneratedReportBound (report_height_positive)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftReportQuotientBound (report_split_stage_paid)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget weightedChargeMass)
open RetainedNonprincipalReportRightBudget (residueHorizontalTarget right_distance_at_report_scales)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourIntegration (quotientSample)
open RetainedRootPhaseSchedule (clock)
open RetainedScheduledContourResidual (precisionDenominator)
open RetainedScheduledOccurrenceContour (kernelPrecision scaleFactor sampleClock scale_factor_positive)
open RetainedSelectedHeightClearance (height_guard_congr)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSelectedSignedContour (horizontalSample)
open RetainedSignedGaussianResidual (residues)
open RetainedUniformRootPhaseCaps (capOfRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare the actual nonprincipal right fold to the crossed residues times
the sampled turn. The error is the original residual and left-side budgets
plus three quarters. All four edges use the computed report marks and one row clock. -/
theorem right_distance_to_residue_at_report_scales (k n₀ y q ordinal H D : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) (hD : Γ ⊢[PRAAx] le one D) :
    let h := reportHT y
    let J := reportJT q y
    let s := reportSplitStage q J (reportLT n₀)
    let R := nonprincipalRoots q ordinal J s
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
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator R) H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    let t := clock C V+num 3
    let W := weightedChargeMass chargeBody J h q
    let E := chargeDenominator*(unit k*weightDenominator J)
    let F := ceilingNumerator k y*(num 2301*(W+W))
    Γ ⊢[PRAAx] distanceBounded (quotientSample K y h q ordinal J s (A*S) H (A*U))
      (qmul (residues K y h q ordinal J s (A*S) (A*L) (A*U)) (qmul twiceImaginary (piSample t)))
      ((one*E+F*D)*num 8+num 6*(D*E)) ((D*E)*num 8) := by
  intro h J s R N M lo hi a b S L U B C V p A K t W E F
  let G := safetyDenominator R
  let X := qsub (horizontalSample K y h q ordinal J s (A*S) (A*L) zero (A*U))
    (horizontalSample K y h q ordinal J s (A*S) (A*L) (A*U) zero)
  let Y := qmul (residues K y h q ordinal J s (A*S) (A*L) (A*U)) (qmul twiceImaginary (piSample t))
  have hy₁ : Γ ⊢[PRAAx] le one y := le_trans (Common.one_le_succ (num 99)) hy
  have hh := (report_smoothing_guards y hy).andE₁
  have hJ := report_height_positive (Γ := Γ) q y
  have hs := report_split_stage_paid q J (reportLT n₀) hq (strictBinaryLength_positive (two*n₀))
  have checked := computed_report_residual_weight_height y h q ordinal J s H h D
    hy₁ hh hq ho hJ hWin hH hs hD
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hA := scale_factor_positive (Γ := Γ) C p B H J y h V R
  have hS : Γ ⊢[PRAAx] le one (A*S) := positive_product _ _ hA
    (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R))
  have hG := safety_positive (Γ := Γ) R
  have success := split_success q ordinal J s hq ho hs
  have base := marked_height_guards q J R (radiusMark J R true) (radiusMark J R false) N checked.andE₂.andE₁
  have bottom := height_guard_congr R (A*S) (A*zero) (A*U) zero (A*U) G (mul_zero A) (.eqRefl _)
    (height_guard_scale A R S zero U one G base.andE₁)
  have top := height_guard_congr R (A*S) (A*U) (A*zero) (A*U) zero G (.eqRefl _) (mul_zero A)
    (height_guard_scale A R S U zero one G base.andE₂)
  have bRead : Γ ⊢[PRAAx] horizontalSample K y h q ordinal J s (A*S) (A*L) zero (A*U) ≐
      markedEdge K q y R N a A false :=
    horizontal_fold_of_clearance K y h q ordinal J s (A*S) (A*L) zero (A*U) one G
      hS (le_refl one) hG success bottom
  have tRead : Γ ⊢[PRAAx] horizontalSample K y h q ordinal J s (A*S) (A*L) (A*U) zero ≐
      markedEdge K q y R N a A true :=
    horizontal_fold_of_clearance K y h q ordinal J s (A*S) (A*L) (A*U) zero one G
      hS (le_refl one) hG success top
  have horizontal : Γ ⊢[PRAAx] bounded X (num 6) (num 8) :=
    bound_congr (qsub_congr bRead tRead).eqSymm (.eqRefl _) (.eqRefl _)
      (nonprincipal_marked_horizontal_bound K q ordinal y s N a A hy₁ hh hq ho hs hA hN checked.andE₁)
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have fromZero := (distance_zero_iff X (num 6) (num 8) h8).iffMpr horizontal
  have shift := difference_distance Y Y X qzero zero (num 6) (num 8) h8
    (distance_refl_zero Y (num 8) h8) fromZero
  have target : Γ ⊢[PRAAx] distanceBounded (qsub Y X) Y (num 6) (num 8) :=
    distance_congr (.eqRefl _) (qsub_zero_right Y (qmul_canonical _ _)) (zero_add _)
      (.eqRefl _) shift
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive J))
  exact distance_triangle _ _ _ _ _ _ _ (positive_product _ _ hD hE) h8
    (right_distance_at_report_scales k n₀ y q ordinal H D hy hny hyn hq ho hWin hH hD) target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportResidue
