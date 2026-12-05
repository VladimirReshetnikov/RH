import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedPrincipalHorizontalCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalCenteredContour
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalReportLeftBudget

/-! The centered principal right-edge comparison with the three side budgets paid. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportRightBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterMachinFullTurnName (fullTurnName)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (positive_product qmul qmul_canonical)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalLinearProduct (qadd_commutative)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qsub_congr reverse_difference)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalPoleContourGuards (pole)
open PrincipalScheduledPoleResidual (computed_principal_pole_residual_at)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedContourAppendPoint (appendPoint)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalMarkedResidual (left_mesh_positive height_mesh_positive)
open RetainedHorizontalMarkSearch (findMark)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftGeneratedReportBound (report_height_positive)
open RetainedLeftReportSamplerClock (report_left_clock_le_sample_clock)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData weightedChargeMass)
open RetainedPerronTurnNormalization (full_turn_lower_six normalizeContour)
open RetainedPrincipalCenteredContour (normalized_right_against_center)
open RetainedPrincipalHorizontalCorrection (principal_corrected_marked_edge_bound)
open RetainedPrincipalLeftBinMark (computed_principal_left_mark principalRoots)
open RetainedPrincipalPoleCenter (center)
open RetainedPrincipalReportLeftBudget (principal_corrected_left_bound)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleResidueSampling (residueFold)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold rootContribution)
open RetainedRootPhaseSchedule (clock refinement_positive)
open RetainedScheduledOccurrenceContour (kernelPrecision meshFactor sampleClock sampleClockAt scaleFactor)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedUniformRootPhaseCaps (capOfRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem normalized_sides_bound (v z bottom top left L E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (bot : Γ ⊢[PRAAx] bounded bottom (num 4) (num 8))
    (up : Γ ⊢[PRAAx] bounded top (num 4) (num 8))
    (lhs : Γ ⊢[PRAAx] bounded left L E) :
    Γ ⊢[PRAAx] bounded
      (qmul (reciprocal (ap2 fullTurnName v z)) (qsub (qsub bottom top) left)) (E+L) (num 6*E) := by
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have horizontal : Γ ⊢[PRAAx] bounded (qsub bottom top) (num 8) (num 8) :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ h8 bot (bounded_negative _ _ _ h8 up))
  have resized : Γ ⊢[PRAAx] bounded (qsub bottom top) E E :=
    bounded_radius_mono _ _ _ _ _ h8 hE (le_congr (.eqRefl _) (mul_comm _ _) (le_refl _)) horizontal
  have sides := bounded_sum_same _ _ _ _ _ hE resized (bounded_negative _ _ _ hE lhs)
  have h6 : Γ ⊢[PRAAx] le one (num 6) := Common.one_le_succ (num 5)
  have inv := inverse_bound _ (num 6) one h6 (le_refl one) (full_turn_lower_six (Γ := Γ) v z)
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ h6 hE inv sides)

/-- Any paid refinement and clocks give the normalized principal right fold
within the sampled residual, pole sampling, and normalized side budgets of the
main term minus the actual crossed residues. -/
theorem principal_right_distance_at_report_clocks (z k n₀ y q H D F K t : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hD : Γ ⊢[PRAAx] le one D) :
    let h := reportHT y
    let J := reportJT q y
    let R := principalRoots q J (reportLT n₀)
    let N := reportLeftDivisions R J y h
    let Q := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N Q
    let X := leftNumerator N Q a
    let U := heightNumerator J N Q b
    let P := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U P
    let V := succ ((length P+two)*two*D)
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator P) H V
    let A := F*commonDenominator P
    let RV := windowQueries J (A*S) H (A*U)
    let RW := windowWeights K y h (A*S) H (A*U)
    let right := qsub (perRootFold P RV RW (two*(A*U)))
      (qmul (radiusPoint two one) (rootContribution P RV RW (two*(A*U)) (length R)))
    let roots := residueFold K y h J S X U R
    let d := (two*h)*unit K
    let M := weightedChargeMass chargeBody J h q
    let E := chargeDenominator*(unit k*weightDenominator J)
    let L := ceilingNumerator k y*(num 2304*(M+M))
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V P) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V P S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] le (sampleClock C p B H J y h V P S) K) →
    (Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right) (qsub (center y h) roots)
      ((one*d+phaseBudget y h*D)*(num 6*E)+(E+L)*(D*d)) ((D*d)*(num 6*E))) := by
  intro h J R N Q lo hi a b S X U P B C V p A RV RW right roots d M E L hF hK ht hOld
  have hy := le_trans hn₀ hny
  have hy₁ := le_trans (Common.one_le_succ (Γ := Γ) (num 99)) hy
  have hh := (report_smoothing_guards y hy).andE₁
  have hF₁ : Γ ⊢[PRAAx] le one F := le_trans (refinement_positive _ _ _ _ _ _) hF
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ hF₁ (common_denominator_positive P)
  have cut := report_length_paid (Γ := Γ) n₀ hn₀
  have mark := computed_principal_left_mark q J h (reportLT n₀) y h hq cut
  have ha : Γ ⊢[PRAAx] le a N := mark.andE₁
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hQ := height_mesh_positive (Γ := Γ) R
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hQ
  have hJ := report_height_positive (Γ := Γ) q y
  have hH₁ := le_trans (Common.one_le_succ (Γ := Γ) J) hWin
  have hy₃ : Γ ⊢[PRAAx] le (num 3) y := le_trans (le_of_eq_add (d := num 97) (by ipra_ring)) hy
  have checked := computed_principal_pole_residual_at y h q J (reportLT n₀) H h D F K t
    hy₁ hh hq cut hJ hWin hH hD hF hK ht
  have residual := checked.andE₂.andE₂.andE₂.andE₂
  have close := normalized_right_against_center t z K y h J S X U A H R one D
    hy₁ hh hA hD residual.andE₂ residual.andE₁
  have leftClock := le_trans (report_left_clock_le_sample_clock C p n₀ y h H J V P S
    hy₃ hny hh hH₁ hS) hOld
  let corrected (W weights size : PTm n) := qsub (perRootFold P W weights size)
    (qmul (radiusPoint two one) (rootContribution P W weights size (length R)))
  let horizontal (pos neg : PTm n) := corrected
    (RetainedHorizontalContourFold.queryRows J (A*S) (A*X) pos neg)
    (RetainedHorizontalContourFold.weightRows K y h (A*S) (A*X) pos neg) (rowCount (A*S) (A*X))
  let left := corrected (RetainedLeftContourFold.queryRows J (A*S) (A*X) (A*U))
    (RetainedLeftContourFold.weightRows K y h (A*S) (A*X) (A*U)) (two*(A*U))
  let side := qmul (reciprocal (ap2 fullTurnName t z))
    (qsub (qsub (horizontal zero (A*U)) (horizontal (A*U) zero)) left)
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive J))
  have bot : Γ ⊢[PRAAx] bounded (horizontal zero (A*U)) (num 4) (num 8) :=
    principal_corrected_marked_edge_bound K q y (reportLT n₀) N a A false hy₁ hh hq cut hA hN ha
  have top : Γ ⊢[PRAAx] bounded (horizontal (A*U) zero) (num 4) (num 8) :=
    principal_corrected_marked_edge_bound K q y (reportLT n₀) N a A true hy₁ hh hq cut hA hN ha
  have leftBound : Γ ⊢[PRAAx] bounded left L E :=
    principal_corrected_left_bound K k n₀ y q b A hn₀ hy hyn hq hA checked.andE₂.andE₁ leftClock
  have pay : Γ ⊢[PRAAx] bounded side (E+L) (num 6*E) :=
    normalized_sides_bound t z _ _ left L E hE bot top leftBound
  let target := qsub (center y h) roots
  have same : Γ ⊢[PRAAx] qsub (qsub side (qsub roots (center y h))) target ≐ side :=
    (qsub_congr ((qadd_congr (.eqRefl side) (reverse_difference roots (center y h)).eqSymm).eqTrans
      (qadd_commutative side target)) (.eqRefl target)).eqTrans
      (qadd_sub_cancel target side (qmul_canonical _ _))
  have paid : Γ ⊢[PRAAx] distanceBounded (qsub side (qsub roots (center y h))) target (E+L) (num 6*E) :=
    bound_congr same.eqSymm (.eqRefl _) (.eqRefl _) pay
  have hd : Γ ⊢[PRAAx] le one (D*d) := positive_product _ _ hD
    (positive_product _ _ (positive_product _ _ Common.one_le_two hh) (unit_positive K))
  have h6E : Γ ⊢[PRAAx] le one (num 6*E) := positive_product _ _ (Common.one_le_succ (num 5)) hE
  exact distance_triangle _ _ _ _ _ _ _ hd h6E close paid

/-- The original report mesh and precision give the normalized principal right fold
within the sampled residual, pole sampling, and normalized side budgets of the
main term minus the actual crossed residues. -/
theorem principal_right_distance_at_report_scales (z k n₀ y q H D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hD : Γ ⊢[PRAAx] le one D) :
    let h := reportHT y
    let J := reportJT q y
    let R := principalRoots q J (reportLT n₀)
    let N := reportLeftDivisions R J y h
    let Q := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N Q
    let X := leftNumerator N Q a
    let U := heightNumerator J N Q b
    let P := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U P
    let V := succ ((length P+two)*two*D)
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator P) H V
    let A := scaleFactor C p B H J y h V P
    let K := sampleClock C p B H J y h V P S
    let t := clock C V
    let RV := windowQueries J (A*S) H (A*U)
    let RW := windowWeights K y h (A*S) H (A*U)
    let right := qsub (perRootFold P RV RW (two*(A*U)))
      (qmul (radiusPoint two one) (rootContribution P RV RW (two*(A*U)) (length R)))
    let roots := residueFold K y h J S X U R
    let d := (two*h)*unit K
    let M := weightedChargeMass chargeBody J h q
    let E := chargeDenominator*(unit k*weightDenominator J)
    let L := ceilingNumerator k y*(num 2304*(M+M))
    Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right) (qsub (center y h) roots)
      ((one*d+phaseBudget y h*D)*(num 6*E)+(E+L)*(D*d)) ((D*d)*(num 6*E)) := by
  intro h J R N Q lo hi a b S X U P B C V p A K t RV RW right roots d M E L
  exact principal_right_distance_at_report_clocks z k n₀ y q H D
    (meshFactor C p B H J y h V P) K t hn₀ hny hyn hq hWin hH hD
    (le_refl _) (le_refl _) (le_refl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportRightBudget
