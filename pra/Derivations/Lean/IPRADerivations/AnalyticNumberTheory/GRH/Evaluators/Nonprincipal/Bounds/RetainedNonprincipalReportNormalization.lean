import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalReportResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronTurnNormalization

/-! Normalize the actual nonprincipal report edge at its original contour clock. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinFullTurnName (fullTurnName)
open CharacterMachinPhaseAlgebra (full_turn_phase_literal)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget weightedChargeMass)
open RetainedNonprincipalReportResidue (right_distance_to_residue_at_report_scales)
open RetainedPerronTurnNormalization (normalizeContour normalize_contour_residue_distance_six)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourIntegration (quotientSample)
open RetainedRootPhaseSchedule (clock)
open RetainedScheduledContourResidual (precisionDenominator)
open RetainedScheduledOccurrenceContour (kernelPrecision scaleFactor sampleClock)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSignedGaussianResidual (residues)
open RetainedUniformRootPhaseCaps (capOfRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the original nonprincipal report geometry, dividing the oriented right
edge by the sampled Machin turn compares it directly with the negative
crossed-residue sum. The normalization divides the full error by six. -/
theorem normalized_right_distance_to_residue_at_report_scales (k n₀ y q ordinal H D z : PTm n)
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
    let t := clock C V
    let W := weightedChargeMass chargeBody J h q
    let E := chargeDenominator*(unit k*weightDenominator J)
    let F := ceilingNumerator k y*(num 2301*(W+W))
    Γ ⊢[PRAAx] distanceBounded (normalizeContour t z (quotientSample K y h q ordinal J s (A*S) H (A*U)))
      (qnegative (residues K y h q ordinal J s (A*S) (A*L) (A*U)))
      ((one*E+F*D)*num 8+num 6*(D*E)) (num 6*((D*E)*num 8)) := by
  intro h J s R N M lo hi a b S L U B C V p A K t W E F
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive J))
  have den := positive_product _ _ (positive_product _ _ hD hE) (Common.one_le_succ (num 7))
  have phase := (CharacterMachinFullTurnName.name_at (Γ := Γ) t one z (le_refl one)).eqTrans
    (full_turn_phase_literal t)
  exact normalize_contour_residue_distance_six t z _ _ _ _ den
    (distance_congr (.eqRefl _) (qmul_congr (.eqRefl _) phase.eqSymm) (.eqRefl _) (.eqRefl _)
      (right_distance_to_residue_at_report_scales k n₀ y q ordinal H D hy hny hyn hq ho hWin hH hD))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportNormalization
