import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardCut
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalJointReportBound

/-!
# The principal report average from the crossed-root cut

`RetainedPrincipalJointReportBound.certified_principal_report_average_bound` bounds the smoothed
principal sample of a report about its pole centre,

  `|sampledAverage q (sampleClock q J L) y h − center y h| ≤ 5638 · (isqrt y + 1) · L²`

(`J = reportJT q y`, `L = reportLT n₀`, `h = reportHT y`), from the left certificate bit
`leftCertificateBit q n₀ y = 1`. The bit is used once, to derive the crossed-root cut
`RHRootGuardCut.markedCut n₀ y q`. This module proves the same three statements from the cut:

* `average_against_center_of_cut` (`principal_report_average_against_center`);
* `average_with_paid_perron_of_cut` (`principal_report_average_against_center_with_paid_perron`);
* `principal_average_of_cut` (`certified_principal_report_average_bound`).

The proofs are those of the originals with `principal_right_paid_from_center_at` replaced by
`RHRootGuardCut.principal_right_paid_of_cut`.

Not proved: `markedCut n₀ y q`, the hypothesis `hcut` of each theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 810000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardAverage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterMachinFullTurnName (fullTurnName)
open ComplexQuarticDyadicTail (dyadic)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalPoleContourGuards (pole)
open PrincipalRightCorrectedFold
  (principalRightFold principalFoldData principalFoldBody foldWithPoleData subst_foldWithPoleData)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedBudget (majorantBits)
open RetainedContourAppendPoint (appendPoint)
open RetainedHorizontalMarkSearch (findMark)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedInteriorWeightedPole (subst_windowQueries)
open RetainedCrossedRootReportScale (report_dyadic_guards)
open RetainedPerronCommonClosureMesh (commonClosureRefinement common_refinement_for_root_mesh)
open RetainedPerronCommonCutoffClocks
  (commonRefinementBudgetAtHeight commonTurnPrecision common_refinement_budget_at_height_positive)
open RetainedPerronMixedPayments (closingWindingIndex)
open RetainedPerronTurnNormalization (normalizeContour)
open RetainedPrimePowerEulerName (shell)
open RetainedPrincipalFiniteEulerSchedule (observation mixed_euler_schedule)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedPrincipalMarkedResidue (residueReportDenominator)
open RetainedPrincipalMixedPerronAverage (sampledAverage)
open RetainedPrincipalReportEulerAverage
  (reportAverageRadius reportEulerRadius reportPerronPrecision report_average_radius_paid report_euler_radius_paid
    normalized_principal_report_right_and_average)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (heightNumerator meshDenominator)
open RetainedRegularContourColumns (windowWeights)
open GaussianRationalSumSegments (subst_segment)
open RetainedRightContourRootSum (subst_weightRows)
open RetainedRightContourPrecision (windowQueries)
open RetainedRootPhaseSchedule (clock refinement_positive)
open RetainedScheduledOccurrenceContour (kernelPrecision meshFactor sampleClockAt sampleClock)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedPrincipalJointReportBound (principalReportRefinement)
open RHRootGuardCut (markedCut principal_right_paid_of_cut)

open private folded_geometry_congr from
  IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalJointReportBound

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual principal sample and pole center use one paid rectangle.
The crossed-root cut is a hypothesis. -/
theorem average_against_center_of_cut (v n₀ y q H D z : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hcut : Γ ⊢[PRAAx] markedCut n₀ y q) :
    let h := reportHT y
    let J := reportJT q y
    let L := reportLT n₀
    let F := principalReportRefinement v n₀ y q H D
    let radius := reportAverageRadius v n₀ y q H F
    let A := num 5635*(succ (isqrt y)*(L*L))
    Γ ⊢[PRAAx] le one radius.2 ⋏
      distanceBounded (sampledAverage q (RetainedPrincipalFiniteEulerSchedule.sampleClock q J L) y h)
        (RetainedPrincipalPoleCenter.center y h) (radius.1+A*radius.2) radius.2 := by
  intro h J L F radius A
  let R := principalRoots q J L
  let N := reportLeftDivisions R J y h
  let M := reportHeightDivisions R
  let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
  let S := meshDenominator N M
  let U := heightNumerator J N M b
  let P := appendPoint R (pole J)
  let B := binaryLength (y+h)
  let C := capOfRoots y h J S U P
  let D' := residueReportDenominator D n₀ y q
  let V := succ ((length P+two)*two*D')
  let Q := commonDenominator P
  let p := kernelPrecision C y h (safetyDenominator R+Q) H V
  let s := observation q J
  let G := two*shell s
  let X := dyadic (shell s)
  let W := closingWindingIndex s v
  let pAvg := reportPerronPrecision v q y H
  let fAvg := commonRefinementBudgetAtHeight pAvg y h G J J S U H W X
  let rootMesh := meshFactor C p B H J y h V P
  let f := commonClosureRefinement J J S U (fAvg*rootMesh)
  let a := f*Q
  let aAvg := commonClosureRefinement J J S U F
  let kOld := sampleClock C p B H J y h V P S
  let kNew := sampleClockAt C p B H J y h V P S f
  let K := (kOld+kNew)+pAvg
  let tCenter := clock C V
  let tAvg := commonTurnPrecision pAvg y h G J J S H W X
  let t := tCenter+tAvg
  let turn := reciprocal (ap2 fullTurnName t z)
  let sample := sampledAverage q (RetainedPrincipalFiniteEulerSchedule.sampleClock q J L) y h
  let avgEdge := principalRightFold K y h q J L (aAvg*S) H (aAvg*U)
  let centerEdge := principalRightFold K y h q J L (a*S) H (a*U)
  let target := RetainedPrincipalPoleCenter.center y h
  have hy := le_trans hn₀ hny
  have hL := report_length_paid n₀ hn₀
  have schedule := mixed_euler_schedule q J L hq hL
  have hX : Γ ⊢[PRAAx] le one X := schedule.andE₂.andE₁
  have hfAvg := common_refinement_budget_at_height_positive pAvg y h G J J S U H W X hX
  have hRoot : Γ ⊢[PRAAx] le one rootMesh := refinement_positive _ _ _ _ _ _
  have hQ : Γ ⊢[PRAAx] le one Q := common_denominator_positive P
  have shared := common_refinement_for_root_mesh J J S U fAvg rootMesh Q hfAvg hRoot hQ
  have geom : Γ ⊢[PRAAx] aAvg ≐ a := shared.andE₂.andE₂
  have floors : Γ ⊢[PRAAx] le kOld K ⋏ le kNew K ⋏ le pAvg K :=
    .andI (le_trans (le_add_right kOld kNew) (le_add_right _ _))
      (.andI (le_trans (le_add_left kNew kOld) (le_add_right _ _)) (le_add_left _ _))
  have hCenter : Γ ⊢[PRAAx] distanceBounded (normalizeContour t z centerEdge) target A one :=
    principal_right_paid_of_cut z n₀ y q H D f K t hn₀ hny hyn hq hWin hH hqn hcut
      shared.andE₂.andE₁ floors.andE₂.andE₁ (le_add_right tCenter tAvg) floors.andE₁
  have hAvg : Γ ⊢[PRAAx] le one radius.2 ⋏
      distanceBounded (normalizeContour t z avgEdge) sample radius.1 radius.2 :=
    normalized_principal_report_right_and_average v n₀ y q H K F t z hn₀ hy hq hWin hH
      floors.andE₂.andE₂ shared.andE₁ (le_add_left tAvg tCenter)
  have foldEq : Γ ⊢[PRAAx] avgEdge ≐ centerEdge :=
    folded_geometry_congr K y h q J L (aAvg*S) (a*S) H (aAvg*U) (a*U)
      (congrMul geom (.eqRefl S)) (congrMul geom (.eqRefl U))
  have normalizedEq : Γ ⊢[PRAAx] normalizeContour t z avgEdge ≐ normalizeContour t z centerEdge :=
    qmul_congr (.eqRefl turn) (negative_congr foldEq)
  have avgOnCenter : Γ ⊢[PRAAx] distanceBounded sample (normalizeContour t z centerEdge) radius.1 radius.2 :=
    distance_symmetric _ _ _ _ hAvg.andE₁
      (distance_congr normalizedEq (.eqRefl _) (.eqRefl _) (.eqRefl _) hAvg.andE₂)
  have bound := distance_triangle sample (normalizeContour t z centerEdge) target radius.1 radius.2 A one
    hAvg.andE₁ (le_refl one) avgOnCenter hCenter
  exact .andI hAvg.andE₁ (distance_congr (.eqRefl _) (.eqRefl _)
    (congrAdd (Common.mul_one_right radius.1) (.eqRefl _)) (Common.mul_one_right radius.2) bound)

/-- With the actual Perron terms paid, the principal sample is bounded
about the pole center by the root-scale charge and the remaining Euler radius. -/
theorem average_with_paid_perron_of_cut (v n₀ y q H D z : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hcut : Γ ⊢[PRAAx] markedCut n₀ y q) :
    let h := reportHT y
    let J := reportJT q y
    let L := reportLT n₀
    let F := principalReportRefinement v n₀ y q H D
    let euler := reportEulerRadius n₀ y q H F
    let denom := num 6*euler.2
    let A := num 5635*(succ (isqrt y)*(L*L))
    Γ ⊢[PRAAx] le one denom ⋏
      distanceBounded (sampledAverage q (RetainedPrincipalFiniteEulerSchedule.sampleClock q J L) y h)
        (RetainedPrincipalPoleCenter.center y h) (euler.1+num 3*euler.2+A*denom) denom := by
  intro h J L F euler denom A
  let raw := reportAverageRadius v n₀ y q H F
  let E := euler.1+num 3*euler.2
  have base := average_against_center_of_cut v n₀ y q H D z hn₀ hny hyn hq hqn hWin hH hcut
  have perron : Γ ⊢[PRAAx] le one denom ⋏ le (raw.1*denom) (E*raw.2) :=
    report_average_radius_paid v n₀ y q H F hn₀ (le_trans hn₀ hny) hq hv hWin hH base.andE₁
  have pay : Γ ⊢[PRAAx] le ((raw.1+A*raw.2)*denom) ((E+A*denom)*raw.2) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (A*(raw.2*denom)) perron.andE₂)
  exact .andI perron.andE₁
    (distance_radius_mono _ _ _ _ _ _ base.andE₁ perron.andE₁ pay base.andE₂)

/-- The crossed-root cut bounds the actual smoothed prime-power sample about its pole center by a
numerical report radius. -/
theorem principal_average_of_cut (v n₀ y q H D z : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H)
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hcut : Γ ⊢[PRAAx] markedCut n₀ y q) :
    let h := reportHT y
    let J := reportJT q y
    let L := reportLT n₀
    Γ ⊢[PRAAx] distanceBounded
      (sampledAverage q (RetainedPrincipalFiniteEulerSchedule.sampleClock q J L) y h)
      (RetainedPrincipalPoleCenter.center y h) (num 5638*(succ (isqrt y)*(L*L))) one := by
  intro h J L
  let F := principalReportRefinement v n₀ y q H D
  let E := reportEulerRadius n₀ y q H F
  let denom := num 6*E.2
  let scale := succ (isqrt y)*(L*L)
  let A := num 5635*scale
  have hy := le_trans hn₀ hny
  have hL := (report_dyadic_guards n₀ y hy hyn).andE₁
  have hs : Γ ⊢[PRAAx] le one scale :=
    positive_product _ _ (Common.one_le_succ _) (positive_product _ _ hL hL)
  have raw :=
    average_with_paid_perron_of_cut v n₀ y q H D z hn₀ hny hyn hq hqn hv hWin hH hcut
  have paid : Γ ⊢[PRAAx] le E.1 (num 12*E.2) := report_euler_radius_paid n₀ y q H F hn₀ hy hq hWin hH
  have h15 : Γ ⊢[PRAAx] le (num 15) (num 18) :=
    le_of_eq_add (d := num 3) (by ipra_ring)
  have total : Γ ⊢[PRAAx] le (E.1+num 3*E.2) (num 3*denom) :=
    le_trans (add_le_add_right (num 3*E.2) paid)
      (le_congr (by ipra_ring) (by dsimp only [denom]; ipra_ring) (mul_le_mul_right E.2 h15))
  have room : Γ ⊢[PRAAx] le (num 3+A) (num 5638*scale) := by
    dsimp only [A]
    ipra_le 3*sl hs
  have radius : Γ ⊢[PRAAx] le ((E.1+num 3*E.2+A*denom)*one) ((num 5638*scale)*denom) :=
    le_trans (le_congr (Common.mul_one_right _).eqSymm (by ipra_ring) (add_le_add_right (A*denom) total))
      (mul_le_mul_right denom room)
  exact distance_radius_mono _ _ _ _ _ _ raw.andE₁ (le_refl one) radius raw.andE₂

/-- **The principal average bound.** The smoothed principal sample of the report at the cutoff `y`,
on the scale `n₀`, is within `5638 · (isqrt y + 1) · L²` of its pole centre (`L = reportLT n₀`). -/
def principalAverageBound (n₀ y q : PTm n) : Fm PTm n :=
  distanceBounded
    (sampledAverage q (RetainedPrincipalFiniteEulerSchedule.sampleClock q (reportJT q y) (reportLT n₀))
      y (reportHT y))
    (RetainedPrincipalPoleCenter.center y (reportHT y))
    (num 5638*(succ (isqrt y)*(reportLT n₀*reportLT n₀))) one

/-- **The principal average bound from the crossed-root cut.** -/
theorem average_bound_of_cut (n₀ y q : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hcut : Γ ⊢[PRAAx] markedCut n₀ y q) :
    Γ ⊢[PRAAx] principalAverageBound n₀ y q :=
  principal_average_of_cut zero n₀ y q (succ (reportJT q y)) one one hn₀ hny hyn hq hqn
    (zero_le _) (le_refl _) (le_of_eq_add (d := num 7) (by ipra_ring)) hcut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardAverage
