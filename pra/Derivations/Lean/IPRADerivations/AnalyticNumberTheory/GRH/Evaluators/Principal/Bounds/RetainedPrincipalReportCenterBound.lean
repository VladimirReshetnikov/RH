import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedReportContourSideBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalMarkedCut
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
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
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
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedInteriorRegularTolerance (regularPrecision precision_paid)
open RetainedKernelNumeratorPolynomial (requiredClock)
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
open RetainedPrincipalMarkedCut (principal_marked_cut_of_certificate)
open RetainedPrincipalMarkedResidue (principal_marked_residue_at_later_clock residueReportDenominator
  residue_report_denominator_positive)
open RetainedPrincipalPoleCenter (center)
open RetainedPrincipalReportRightBudget (principal_right_distance_at_report_clocks)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleResidueSampling (residueFold)
open RetainedRectangleRootSelection (crossingBit heightNumerator leftNumerator meshDenominator)
open RetainedReportContourSideBudget (report_contour_side_paid)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRootPhaseSchedule (clock refinement_positive)
open RetainedScheduledOccurrenceContour (kernelPrecision sampleClock sampleClockAt scaleFactor meshFactor)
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

/-- Pay the crossed roots at any refinement and clocks allowed by the report. The
output retains the explicit side, pole, and contour sampling allowances. -/
theorem principal_right_distance_from_center_at (z k n₀ y q H D F K t : PTm n)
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
    let A := F*commonDenominator P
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
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V P) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V P S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] le (sampleClock C p B H J y h V P S) K) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) aroot))) →
    (Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right) (center y h) (Aerr+Rerr*W) W) := by
  intro h J T R N Q lo hi a b S X U P B C D' V p A right d M E L W Aerr Rerr s i aroot hit hF hK hTurn hOld cut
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
  have hf : Γ ⊢[PRAAx] le one F := le_trans (refinement_positive _ _ _ _ _ _) hF
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ hf (common_denominator_positive P)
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
      (principal_right_distance_at_report_clocks z k n₀ y q H D' F K t hn₀ hny hyn hq hWin hH hD' hF hK hTurn hOld)
  have radius : Γ ⊢[PRAAx] bounded roots Rerr one :=
    round_native_radius roots y T (principal_marked_residue_at_later_clock D n₀ y q H K hn₀ hy hyn hq hqn hOld cut)
  have move : Γ ⊢[PRAAx] distanceBounded (qsub (center y h) roots) (center y h) Rerr one :=
    bound_congr (qadd_sub_cancel (center y h) (qnegative roots) (qnegative_canonical roots)).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ (le_refl one) radius)
  exact bound_congr (.eqRefl _) (congrAdd (Common.mul_one_right Aerr) (.eqRefl _))
    (Common.mul_one_right W) (distance_triangle _ _ _ _ _ _ _ hW (le_refl one) approx move)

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
  exact principal_right_distance_from_center_at z k n₀ y q H D
    (meshFactor C p B H J y h V P) K t hn₀ hny hyn hq hWin hH hqn
    (le_refl _) (le_refl _) (le_refl _) (le_refl _) cut

private theorem phase_budget_at_sample_clock (C y h E H V J R S : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hV : Γ ⊢[PRAAx] le one V) :
    let p := kernelPrecision C y h E H V
    let B := binaryLength (y+h)
    Γ ⊢[PRAAx] le (phaseBudget y h) (unit (sampleClock C p B H J y h V R S)) := by
  intro p B
  let q := regularPrecision y h E H V
  let F := meshFactor C p B H J y h V R
  let N := (num 4*(H+one))*RetainedInteriorRegularRows.cost y h E*(two*V)
  have hq : Γ ⊢[PRAAx] le q p := le_add_right _ _
  have hp : Γ ⊢[PRAAx] le p (sampleClock C p B H J y h V R S) := by
    change Γ ⊢[PRAAx] le p (sampleClockAt C p B H J y h V R S F)
    exact le_trans (show Γ ⊢[PRAAx] le p (requiredClock p B (H+two) ((F*commonDenominator R)*S)) from
      le_add_right _ _) (le_add_right _ _)
  have cap : Γ ⊢[PRAAx] le N (unit p) :=
    le_congr (.eqRefl _) (one_mul _) (precision_paid p y h E H V one (le_refl one) hq)
  have coeff : Γ ⊢[PRAAx] le one ((num 4*(H+one))*(num 166*E)*(two*V)) :=
    positive_product _ _ (positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 3))
        (le_congr (.eqRefl _) (succ_eq_add_one H) (Common.one_le_succ H)))
      (positive_product _ _ (Common.one_le_succ (num 165)) hE))
      (positive_product _ _ Common.one_le_two hV)
  have raw : Γ ⊢[PRAAx] le (phaseBudget y h) N :=
    le_congr (one_mul _) (by dsimp only [N,RetainedInteriorRegularRows.cost]; ipra_ring)
      (mul_le_mul_right (phaseBudget y h) coeff)
  exact le_trans raw (le_trans cap (unit_monotone hp))

/-- The accepted principal report certificate gives an integer-scale
error bound for the pole-corrected right fold at any paid common grid and clocks. -/
theorem principal_right_paid_from_center_at (z n₀ y q H D F K t : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hqn : Γ ⊢[PRAAx] le q n₀)
    (hcert : Γ ⊢[PRAAx] leftCertificateBit q n₀ y ≐ one) :
    let h := reportHT y
    let J := reportJT q y
    let T := reportLT n₀
    let R := principalRoots q J T
    let N := reportLeftDivisions R J y h
    let Q := reportHeightDivisions R
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N Q
    let U := heightNumerator J N Q b
    let P := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U P
    let D' := residueReportDenominator D n₀ y q
    let V := succ ((length P+two)*two*D')
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator P) H V
    let A := F*commonDenominator P
    let right := principalRightFold K y h q J T (A*S) H (A*U)
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V P) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V P S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] le (sampleClock C p B H J y h V P S) K) →
    (Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right) (center y h)
      (num 5635*(succ (isqrt y)*(T*T))) one) := by
  intro h J T R N Q b S U P B C D' V p A right hF hK hTurn hOld
  let k := succ T
  let d := (two*h)*unit K
  let M := weightedChargeMass chargeBody J h q
  let E := chargeDenominator*(unit k*weightDenominator J)
  let L := ceilingNumerator k y*(num 2304*(M+M))
  let W := (D'*d)*(num 6*E)
  let Aerr := (one*d+phaseBudget y h*D')*(num 6*E)+(E+L)*(D'*d)
  let Rerr := num 323*(T*T)*succ (isqrt y)
  let a := succ (isqrt y)
  let g := a*(T*T)
  let e := safetyDenominator R+commonDenominator P
  have hy := le_trans hn₀ hny
  have hh := (report_smoothing_guards y hy).andE₁
  have hD' : Γ ⊢[PRAAx] le one D' := residue_report_denominator_positive D n₀ y q
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive J))
  have h2h := positive_product _ _ Common.one_le_two hh
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ h2h (unit_positive K)
  have hW : Γ ⊢[PRAAx] le one W := positive_product _ _
    (positive_product _ _ hD' hd) (positive_product _ _ (Common.one_le_succ (num 5)) hE)
  have ht := (RetainedCrossedRootReportScale.report_dyadic_guards n₀ y hy hyn).andE₁
  have hg : Γ ⊢[PRAAx] le one g := positive_product _ _ (Common.one_le_succ (isqrt y))
    (positive_product _ _ ht ht)
  have shape : Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right) (center y h) (Aerr+Rerr*W) W :=
    principal_right_distance_from_center_at z k n₀ y q H D F K t hn₀ hny hyn hq hWin hH hqn hF hK hTurn hOld
      (principal_marked_cut_of_certificate n₀ y q hn₀ hq hcert)
  have hp : Γ ⊢[PRAAx] le (phaseBudget y h) (unit K) :=
    le_trans (phase_budget_at_sample_clock C y h e H V J P S
      (le_trans (common_denominator_positive P) (le_add_left _ _)) (Common.one_le_succ _))
      (unit_monotone hOld)
  have phase : Γ ⊢[PRAAx] le (phaseBudget y h) d :=
    le_trans hp (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit K) h2h))
  have round : Γ ⊢[PRAAx] le (one*d+phaseBudget y h*D') (two*(D'*d)) := by
    have first := mul_le_mul_right d hD'
    have second := mul_le_mul_right D' phase
    exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ first second)
  have side : Γ ⊢[PRAAx] le (E+L) ((num 5310*g)*(num 6*E)) :=
    report_contour_side_paid q n₀ y J hn₀ hy hyn hq hqn
  have errors : Γ ⊢[PRAAx] le Aerr ((two+num 5310*g)*W) :=
    le_congr (.eqRefl _) (by dsimp only [W]; ipra_ring)
      (add_le_add₂ (mul_le_mul_right (num 6*E) round) (mul_le_mul_right (D'*d) side))
  have residue : Γ ⊢[PRAAx] Rerr ≐ num 323*g := by dsimp only [Rerr,g,a]; ipra_ring
  have budget : Γ ⊢[PRAAx] le ((two+num 5310*g)+num 323*g) (num 5635*g) := by
    ipra_le 2*sl hg
  have bound : Γ ⊢[PRAAx] le ((two+num 5310*g)+Rerr) (num 5635*g) :=
    le_congr (congrAdd (.eqRefl _) residue.eqSymm) (.eqRefl _) budget
  have sum : Γ ⊢[PRAAx] le (Aerr+Rerr*W) (((two+num 5310*g)+Rerr)*W) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (Rerr*W) errors)
  have tolerance : Γ ⊢[PRAAx] le ((Aerr+Rerr*W)*one) ((num 5635*g)*W) :=
    le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (le_trans sum (mul_le_mul_right W bound))
  exact distance_radius_mono _ _ _ _ _ _ hW (le_refl one) tolerance shape

/-- The accepted principal report certificate gives an integer-scale
error bound for the actual pole-corrected right fold. -/
theorem principal_right_paid_from_center (z n₀ y q H D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hqn : Γ ⊢[PRAAx] le q n₀)
    (hcert : Γ ⊢[PRAAx] leftCertificateBit q n₀ y ≐ one) :
    let h := reportHT y
    let J := reportJT q y
    let T := reportLT n₀
    let R := principalRoots q J T
    let N := reportLeftDivisions R J y h
    let Q := reportHeightDivisions R
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N Q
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
    Γ ⊢[PRAAx] distanceBounded (normalizeContour t z right) (center y h)
      (num 5635*(succ (isqrt y)*(T*T))) one := by
  intro h J T R N Q b S U P B C D' V p A K t right
  exact principal_right_paid_from_center_at z n₀ y q H D (meshFactor C p B H J y h V P) K t
    hn₀ hny hyn hq hWin hH hqn hcert (le_refl _) (le_refl _) (le_refl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportCenterBound
