import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalMarkedResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalReportRightBudget

import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightCorrectedFold

/-! The corrected right fold and crossed-root estimate on one principal report rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportCenterBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open CharacterMachinFullTurnName (fullTurnName)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric
  (bounded bounded_of_cleared comparison_to_cleared distanceBounded qnegative qnegative_canonical
    qnormSq qnormSq_represents qsub)
open GaussianRationalReciprocal (bound_congr bounded_negative reciprocal)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalPoleContourGuards (pole)
open PrincipalRightCorrectedFold (principalRightFold principal_right_fold_corrected_contour)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RetainedContourAppendPoint (appendPoint)
open RetainedCrossedRootBin (realCut)
open RetainedCrossedRootNativeBudget (nativeRootNorm)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive)
open RetainedHorizontalMarkSearch (findMark)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftGeneratedReportBound (report_height_positive)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData weightedChargeMass)
open RetainedPerronTurnNormalization (normalizeContour)
open RetainedPrincipalCircleCap (actual_principal_mark)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedPrincipalMarkedResidue (principal_marked_residue_at_common_clock residueReportDenominator
  residue_report_denominator_positive)
open RetainedPrincipalPoleCenter (center)
open RetainedPrincipalReportRightBudget (principal_right_distance_at_report_scales)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleResidueSampling (residueFold)
open RetainedRectangleRootSelection (crossingBit heightNumerator leftNumerator meshDenominator)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRootPhaseSchedule (clock)
open RetainedScheduledOccurrenceContour (kernelPrecision sampleClock scaleFactor scale_factor_positive)
open RetainedSelectedSignedRectangleClock (selected_height_window)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedUniformRootPhaseCaps (capOfRoots)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem round_native_radius (z y T : PTm n) (h : Γ ⊢[PRAAx] nativeRootNorm z y T) :
    Γ ⊢[PRAAx] bounded z (num 323*(T*T)*succ (isqrt y)) one := by
  let a := rawGaussian z
  let E := rawDen z
  let F := num 323*(T*T)
  let N := (F*F)*y
  let A := F*succ (isqrt y)
  have hE : Γ ⊢[PRAAx] le one E := raw_den_positive z
  have hn := qnormSq_represents z a E hE (raw_represents z)
  have ht := normalize_preserves_value (ZT.ofNat N) one (le_refl (Γ := Γ) one)
  have hc := comparison_to_cleared _ _ _ _ _ _ hn ht h
  have hy : Γ ⊢[PRAAx] le y (succ (isqrt y)*succ (isqrt y)) :=
    le_of_lt (le_congr (.eqRefl _) (congrMul (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm)
      (lt_isqrt_succ_sq y))
  have ha : Γ ⊢[PRAAx] le N (A*A) :=
    le_congr (.eqRefl _) (by dsimp only [A]; ipra_ring) (mul_le_mul_left (F*F) hy)
  exact bounded_of_cleared z a E A one hE (le_refl one) (raw_represents z)
    (le_congr (by ipra_ring) (.eqRefl _) (le_trans hc (mul_le_mul_right (E*E) ha)))

/-- Pay the crossed roots on the normalized right fold's own clock. The
output retains the explicit side, pole, and contour sampling allowances. -/
theorem principal_right_distance_from_center (z k n₀ y q H D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hqn : Γ ⊢[PRAAx] le q n₀) :
    let h := reportHT y
    let J := reportJT q y
    let T := reportLT n₀
    let R := principalRoots q J T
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
    let D' := residueReportDenominator D n₀ y q
    let V := succ ((length P+two)*two*D')
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator P) H V
    let A := scaleFactor C p B H J y h V P
    let K := sampleClock C p B H J y h V P S
    let t := clock C V
    let right := principalRightFold K y h q J T (A*S) H (A*U)
    let d := (two*h)*unit K
    let M := weightedChargeMass chargeBody J h q
    let E := chargeDenominator*(unit k*weightDenominator J)
    let L := ceilingNumerator k y*(num 2304*(M+M))
    let W := (D'*d)*(num 6*E)
    let Aerr := (one*d+phaseBudget y h*D')*(num 6*E)+(E+L)*(D'*d)
    let Rerr := num 323*(T*T)*succ (isqrt y)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let aroot := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) aroot ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) aroot))) →
    (Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right) (center y h) (Aerr+Rerr*W) W) := by
  intro h J T R N Q lo hi a b S X U P B C D' V p A K t right d M E L W Aerr Rerr s i aroot hit cut
  let roots := residueFold K y h J S X U R
  have hy := le_trans hn₀ hny
  have hh := (report_smoothing_guards y hy).andE₁
  have hD' : Γ ⊢[PRAAx] le one D' := residue_report_denominator_positive D n₀ y q
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive J))
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _
    (positive_product _ _ Common.one_le_two hh) (unit_positive K)
  have hW : Γ ⊢[PRAAx] le one W := positive_product _ _
    (positive_product _ _ hD' hd) (positive_product _ _ (Common.one_le_succ (num 5)) hE)
  have cutLength := report_length_paid n₀ hn₀
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hQ := height_mesh_positive (Γ := Γ) R
  have hA := scale_factor_positive (Γ := Γ) C p B H J y h V P
  have hS := positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hQ
  have hb := (actual_principal_mark q J T hq cutLength).andE₁
  have hU := (selected_height_window J H N Q b (report_height_positive q y) hN hQ hb hWin).andE₂
  have refined : Γ ⊢[PRAAx] le (A*U) ((A*S)*H) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left A hU)
  have eq := principal_right_fold_corrected_contour K y h q J T (A*S) H (A*U)
    hq cutLength (positive_product _ _ hA hS) hH refined
  have approx : Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right)
      (qsub (center y h) roots) Aerr W := by
    have normalizeEq := qmul_congr (.eqRefl (reciprocal (ap2 fullTurnName t z))) (negative_congr eq)
    exact distance_congr normalizeEq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (principal_right_distance_at_report_scales z k n₀ y q H D' hn₀ hny hyn hq hWin hH hD')
  have radius : Γ ⊢[PRAAx] bounded roots Rerr one :=
    round_native_radius roots y T (principal_marked_residue_at_common_clock D n₀ y q H hn₀ hy hyn hq hqn cut)
  have move : Γ ⊢[PRAAx] distanceBounded (qsub (center y h) roots) (center y h) Rerr one :=
    bound_congr (qadd_sub_cancel (center y h) (qnegative roots) (qnegative_canonical roots)).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ (le_refl one) radius)
  exact bound_congr (.eqRefl _) (congrAdd (Common.mul_one_right Aerr) (.eqRefl _))
    (Common.mul_one_right W) (distance_triangle _ _ _ _ _ _ _ hW (le_refl one) approx move)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportCenterBound
