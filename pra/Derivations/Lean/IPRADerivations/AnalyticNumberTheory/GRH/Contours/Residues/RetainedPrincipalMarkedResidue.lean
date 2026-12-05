import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExteriorFold850
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedSignedRectangleClock
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportHarmonicBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalScheduledRootResidual

/-! The actual principal report geometry supplies the strict crossing
premise of the native crossed-root residue bound. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMarkedResidue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalPoleContourGuards (pole)
open PrincipalScheduledRootResidual (crossed_clearance)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedContourAppendPoint (appendPoint)
open RetainedContourStrictCrossing (right_ne_of_clearance strict_crossing_of_right_ne)
open RetainedCrossedRootBin (realCut)
open RetainedCrossedRootNativeBudget (nativeRootNorm)
open RetainedCrossedRootRounding (paidPrecisionAt roundingCostAt)
open RetainedHorizontalContourClearance (heightGuard rootGapDenominator)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive marked_height_guards safety_positive)
open RetainedHorizontalMarkSearch (findMark)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative)
open RetainedInteriorRegularRows (cost)
open RetainedInteriorRegularTolerance (regularPrecision)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedLeftBinMask (mask)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData)
open RetainedPrincipalCircleCap (actual_principal_mark)
open RetainedPrincipalLeftBinMark (computed_principal_left_mark principalRoots)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleResidueSampling (residueFold)
open RetainedRectangleRootSelection (crossingBit heightNumerator leftNumerator meshDenominator)
open RetainedReportHarmonicBudget (principal_residue_at_report_clock)
open RetainedRightContourKernelError (phaseBudget)
open RetainedScheduledOccurrenceContour (kernelPrecision sampleClock sampleClockAt scaleFactor)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSelectedSignedRectangleClock (selected_height_interval)
open RetainedSignedRectangleClock (selected_left_at_least_quarter)
open RetainedVerticalContourClearance (realGuard realGapNumerator)
open RetainedUniformRootPhaseCaps (capOfRoots)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal computed marks supply all geometric premises of the native
principal crossed-root estimate. Strictness also uses the right margin of
each crossed occurrence in the original principal split. -/
theorem principal_marked_geometry (q J cut y h : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le (num 8) cut) :
    let R := principalRoots q J cut
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N M
    let X := leftNumerator N M a
    let U := heightNumerator J N M b
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let z := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
    Γ ⊢[PRAAx] le one S ⋏ le S (num 4*X) ⋏ le U (S*succ J) ⋏
      .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) z)) := by
  intro R N M lo hi a b S X U s i z hit
  let E := safetyDenominator R
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hM := height_mesh_positive (Γ := Γ) R
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have height := (actual_principal_mark q J cut hq hc).andE₁
  have hU : Γ ⊢[PRAAx] le U (S*succ J) := (selected_height_interval J N M b height).andE₂
  have horizontal : Γ ⊢[PRAAx] heightGuard R S zero U one E ⋏ heightGuard R S U zero one E :=
    marked_height_guards q J R (radiusMark J R true) (radiusMark J R false) N height
  have left : Γ ⊢[PRAAx] realGuard R J X S one E :=
    (computed_principal_left_mark q J h cut y h hq hc).andE₂.andE₁
  have hH : Γ ⊢[PRAAx] le (succ J) (J+num 8) :=
    le_congr (succ_eq_add_one J).eqSymm (.eqRefl _) (add_le_add_left J (Common.one_le_succ (num 7)))
  have right := crossed_clearance q J cut S X U (succ J) S E hq hc hH hS hU
  refine .andI hS (.andI (selected_left_at_least_quarter N M a) (.andI hU (.allI (.impI ?_))))
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (length (s R)) := .hyp0
  have hs : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hb : Δ ⊢[PRAAx] heightGuard (s R) (s S) zero (s U) one (s E) := by
    simpa [s, Δ, Fm.shift, Syn.shift] using horizontal.andE₁.shift.wk
  have ht : Δ ⊢[PRAAx] heightGuard (s R) (s S) (s U) zero one (s E) := by
    simpa [s, Δ, Fm.shift, Syn.shift] using horizontal.andE₂.shift.wk
  have hl : Δ ⊢[PRAAx] realGuard (s R) (s J) (s X) (s S) one (s E) := by
    simpa [s, Δ, Fm.shift, Syn.shift] using left.shift.wk
  have gap : (hit :: Δ) ⊢[PRAAx] le (one*rootGapDenominator (s S) z)
      (s (E+commonDenominator R)*realGapNumerator (s J) (two*s S) (s S) z) :=
    (right.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  have avoid : Δ ⊢[PRAAx] hit ⟶ neg (realPositive (s J) z ≐ two*rawDen z+realNegative z) :=
    .impI (right_ne_of_clearance (s J) (s S) (s (E+commonDenominator R)) z hs.wk gap)
  exact strict_crossing_of_right_ne (s R) (s J) (s S) (s X) (s U) (s E) i hs live hb ht avoid hl

/-- At the actual marks the native constant applies once the analytical
root cutoff holds and the sampling precision pays the rounding allowance. -/
theorem principal_marked_residue_at_report_clock (p r n₀ y q : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀) :
    let h := reportHT y
    let J := reportJT q y
    let T := reportLT n₀
    let R := principalRoots q J T
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N M
    let X := leftNumerator N M a
    let U := heightNumerator J N M b
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let z := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) z))) →
    (Γ ⊢[PRAAx] le (paidPrecisionAt (num 8) r q J y h h R) p) →
    (Γ ⊢[PRAAx] nativeRootNorm (residueFold p y h J S X U R) y T) := by
  intro h J T R N M lo hi a b S X U s i z hit cut paid
  have clock := report_length_paid (Γ := Γ) n₀ hn
  have geometry := principal_marked_geometry q J T y h hq clock
  exact principal_residue_at_report_clock p r n₀ y q J T S X U hn hy hyn hq hqn clock
    geometry.andE₁ geometry.andE₂.andE₁ geometry.andE₂.andE₂.andE₁
    geometry.andE₂.andE₂.andE₂ cut paid

/-- Preserve a requested residual denominator while allowing the same contour
sampler to pay the crossed-root rounding budget. -/
def residueReportDenominator (D n₀ y q : PTm n) : PTm n :=
  let h := reportHT y
  let J := reportJT q y
  let R := principalRoots q J (reportLT n₀)
  succ (D+roundingCostAt (num 8) q J y h h R)

theorem residue_report_denominator_positive (D n₀ y q : PTm n) :
    Γ ⊢[PRAAx] le one (residueReportDenominator D n₀ y q) :=
  Common.one_le_succ _

theorem residue_report_denominator_ge (D n₀ y q : PTm n) :
    Γ ⊢[PRAAx] le D (residueReportDenominator D n₀ y q) :=
  le_trans (le_add_right _ _) (le_succ_self _)

private theorem cross_rounding_clock_paid (R q J y h H D S U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y)
    (hD : Γ ⊢[PRAAx] le (roundingCostAt (num 8) q J y h h R) D) :
    let P := appendPoint R (pole J)
    let C := capOfRoots y h J S U P
    let V := succ ((length P+two)*two*D)
    let W := safetyDenominator R+commonDenominator P
    let p := kernelPrecision C y h W H V
    Γ ⊢[PRAAx] le (paidPrecisionAt (num 8) zero q J y h h R)
      (sampleClock C p (binaryLength (y+h)) H J y h V P S) := by
  intro P C V W p
  let B := binaryLength (y+h)
  let T := scaleFactor C p B H J y h V P*S
  let costAt := roundingCostAt (num 8) q J y h h R
  have hW : Γ ⊢[PRAAx] le one W := le_trans (safety_positive R) (le_add_right _ _)
  have Bpos : Γ ⊢[PRAAx] le one (phaseBudget y h) :=
    le_trans (BlockChain.one_le_pw' (le_trans hy (le_add_right y h)) (num 3)) (le_add_right _ _)
  have hcost : Γ ⊢[PRAAx] le one (cost y h W) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 165)) hW) Bpos
  have hV : Γ ⊢[PRAAx] le D V :=
    le_trans (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D
      (positive_product _ _ (le_trans Common.one_le_two (le_add_left _ _)) Common.one_le_two))) (le_succ_self _)
  have h2V : Γ ⊢[PRAAx] le V (two*V) :=
    le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V Common.one_le_two)
  have lhs : Γ ⊢[PRAAx] le one ((num 4*(H+one))*cost y h W) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 3))
      (le_trans (le_refl one) (le_add_left one H))) hcost
  let M := (num 4*(H+one))*cost y h W*(two*V)
  have enough : Γ ⊢[PRAAx] le costAt M :=
    le_trans hD (le_trans hV (le_trans h2V
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (two*V) lhs))))
  have fits : Γ ⊢[PRAAx] le (binaryLength costAt) (binaryLength M) := by
    refine .orE (lt_or_le (binaryLength M) (binaryLength costAt)) ?_ Prf.hyp0
    exact .botE _ ((binary_length_minimal costAt (binaryLength M) Prf.hyp0).impE
      (le_trans enough.wk (binary_length_correct (Γ := Γ) M).andE₁.wk))
  have regular : Γ ⊢[PRAAx] le (binaryLength M) p := le_add_right _ _
  have required : Γ ⊢[PRAAx] le p (requiredClock p B (H+two) T) := le_add_right _ _
  have sample : Γ ⊢[PRAAx] le (requiredClock p B (H+two) T) (sampleClock C p B H J y h V P S) :=
    le_add_right _ _
  exact le_congr (zero_add (binaryLength costAt)).eqSymm (.eqRefl _)
    (le_trans fits (le_trans regular (le_trans required sample)))

/-- The rounding paid by the original principal report still pays the residue
when the joint contour and Perron schedule chooses a later row clock. -/
theorem principal_marked_residue_at_later_clock (D n₀ y q H K : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀) :
    let h := reportHT y
    let J := reportJT q y
    let T := reportLT n₀
    let R := principalRoots q J T
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N M
    let X := leftNumerator N M a
    let U := heightNumerator J N M b
    let P := appendPoint R (pole J)
    let C := capOfRoots y h J S U P
    let D' := residueReportDenominator D n₀ y q
    let V := succ ((length P+two)*two*D')
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator P) H V
    let K₀ := sampleClock C p (binaryLength (y+h)) H J y h V P S
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let z := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
    (Γ ⊢[PRAAx] le K₀ K) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) z))) →
    (Γ ⊢[PRAAx] nativeRootNorm (residueFold K y h J S X U R) y T) := by
  intro h J T R N M lo hi a b S X U P C D' V p K₀ s i z hit hK cut
  have enough : Γ ⊢[PRAAx] le (roundingCostAt (num 8) q J y h h R) D' :=
    le_trans (le_add_left _ D) (le_succ_self _)
  have hy₁ := le_trans (Common.one_le_succ (Γ := Γ) (num 99)) hy
  exact principal_marked_residue_at_report_clock K zero n₀ y q hn hy hyn hq hqn cut
    (le_trans (cross_rounding_clock_paid R q J y h H D' S U hy₁ enough) hK)

/-- The scheduled principal right contour and the native residue bound can
use the very same sample precision. The computed denominator pays the
rounding cost without an additional precision premise. -/
theorem principal_marked_residue_at_common_clock (D n₀ y q H : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀) :
    let h := reportHT y
    let J := reportJT q y
    let T := reportLT n₀
    let R := principalRoots q J T
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N M
    let X := leftNumerator N M a
    let U := heightNumerator J N M b
    let P := appendPoint R (pole J)
    let C := capOfRoots y h J S U P
    let D' := residueReportDenominator D n₀ y q
    let V := succ ((length P+two)*two*D')
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator P) H V
    let K := sampleClock C p (binaryLength (y+h)) H J y h V P S
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let z := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) z))) →
    (Γ ⊢[PRAAx] nativeRootNorm (residueFold K y h J S X U R) y T) := by
  intro h J T R N M lo hi a b S X U P C D' V p K s i z hit cut
  exact principal_marked_residue_at_later_clock D n₀ y q H K hn hy hyn hq hqn (le_refl _) cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMarkedResidue
