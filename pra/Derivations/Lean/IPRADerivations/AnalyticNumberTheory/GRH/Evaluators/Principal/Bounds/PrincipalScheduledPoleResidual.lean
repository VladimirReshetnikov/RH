import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalScheduledRootResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.PrincipalPoleContourGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourAppendPoint

/-! The principal contour uses the original ordered roots and gives the pole at one weight minus one. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalScheduledPoleResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalPoleContourGuards (pole pole_canonical pole_crosses pole_height_clearances pole_real_clearance pole_right_ne)
open PrincipalScheduledRootResidual (principal_roots_canonical crossed_clearance)
open RetainedContourAppendPoint (appendPoint append_point_length append_point_last append_point_canonical
  append_height_guard append_real_guard rightAvoids append_right_avoids clearance_of_right_avoids)
open RetainedContourStrictCrossing (right_ne_of_clearance)
open RetainedHorizontalContourClearance (heightGuard rootGapDenominator)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedLeftBinMask (mask dataTable)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftComputedBinMask (radiusTable)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedPrincipalCircleCap (actual_principal_mark)
open RetainedPrincipalLeftBinMark (principalRoots computed_principal_left_mark)
open RetainedHorizontalMarkedResidual (marked_height_guards height_mesh_positive left_mesh_positive)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSelectedSignedRectangleClock (selected_height_window)
open RetainedSignedRectangleClock (selected_left_at_least_quarter)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit meshDenominator leftNumerator heightNumerator)
open RetainedRootPhaseSchedule (clock refinement_positive)
open RetainedRootSignedResidual (correctedTableValue corrected_table_residual_of_occurrences)
open RetainedScheduledContourResidual (crossedRightClearance height_guard_widen real_guard_widen
  scheduled_occurrences_of_crossed_clearance_at)
open RetainedScheduledOccurrenceContour (kernelPrecision meshFactor scaleFactor sampleClock sampleClockAt)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedVerticalContourClearance (realGuard realGapNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_avoids_of_clearance (R J S X U T E : PTm n)
    (hT : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] crossedRightClearance R J S X U T E) :
    Γ ⊢[PRAAx] rightAvoids R J S X U := by
  refine .allI (.impI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let r := entry (s R) i
  let Δ := (crossingBit (s J) (s S) (s X) (s U) r ≐ one) :: lt i (length (s R)) :: Γ.map Fm.shift
  have gap : Δ ⊢[PRAAx] le (one*rootGapDenominator (s T) r)
      (s E*realGapNumerator (s J) (two*s T) (s T) r) :=
    (h.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  exact right_ne_of_clearance (s J) (s T) (s E) r (Order.shift_one_le hT).wk.wk gap

/-- The original three coarse side gaps suffice after adding the fixed pole.
The supplied refinement and clocks govern all occurrences, and the final occurrence has
sign minus one and a passing residue mask. -/
theorem scheduled_pole_residual_at (y h q J L H S X U E D z F K t : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le (two*X) S) (hlo : Γ ⊢[PRAAx] le S (num 4*X))
    (hUlo : Γ ⊢[PRAAx] le S U) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hE : Γ ⊢[PRAAx] le two E) (hD : Γ ⊢[PRAAx] le one D) :
    let R := principalRoots q J L
    let Q := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U Q
    let V := succ ((length Q+two)*two*D)
    let W := E+commonDenominator Q
    let p := kernelPrecision C y h W H V
    let A := F*commonDenominator Q
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V Q) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V Q S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] heightGuard R S zero U one E) →
    (Γ ⊢[PRAAx] heightGuard R S U zero one E) →
    (Γ ⊢[PRAAx] realGuard R J X S one E) →
    (Γ ⊢[PRAAx] distanceBounded
      (correctedTableValue (t+num 3) K y h J S X U A H Q (length R)) qzero one D ⋏
        (crossingBit J S X U (entry Q (length R)) ≐ one)) := by
  intro R Q B C V W p A hF hK ht' hb ht hl
  let P := pole J
  have hXS : Γ ⊢[PRAAx] le X S := by ipra_le! with [hX]
  have hE1 : Γ ⊢[PRAAx] le one E := by ipra_pos [hE]
  have hf : Γ ⊢[PRAAx] le one F := le_trans (refinement_positive _ _ _ _ _ _) hF
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos [hf, common_denominator_positive Q]
  have grow : Γ ⊢[PRAAx] le E W := by ipra_le! using [W]
  have hW : Γ ⊢[PRAAx] le one W := by ipra_le! with [hE1, grow]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos
  ipra_rcases pole_height_clearances J S U E hUlo hE1 as ⟨pTop, pBot⟩
  have col := scheduled_occurrences_of_crossed_clearance_at y h B W H J S X U Q z V F K t hy hh
    (binary_length_correct _).andE₁ hS (by ipra_le! with [hX]) hlo hU hW hV
    (append_point_canonical R P (principal_roots_canonical q J L hq hL) (pole_canonical J))
    (height_guard_widen Q S zero U E W (append_height_guard R P S zero U E hb pBot) grow)
    (height_guard_widen Q S U zero E W (append_height_guard R P S U zero E ht pTop) grow)
    (real_guard_widen Q J X S E W (append_real_guard R P J X S E hl (pole_real_clearance J X S E hX hE)) grow)
    hF hK ht'
    (clearance_of_right_avoids Q J S X U (A*S) E
      (append_right_avoids R P J S X U
        (right_avoids_of_clearance R J S X U S (E+commonDenominator R) hS
          (crossed_clearance q J L S X U H S E hq hL hH hS hU))
        (pole_right_ne J)))
  have hi : Γ ⊢[PRAAx] lt (length R) (length Q) := by ipra_le! with [append_point_length R P]
  have out := corrected_table_residual_of_occurrences t z K y h J S X U A H Q (length R) two V hA hV hi col
  have mask : Γ ⊢[PRAAx] crossingBit J S X U (entry Q (length R)) ≐ crossingBit J S X U P := by
    ipra_congr (crossingBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,.eqRefl S,.eqRefl X,.eqRefl U,append_point_last R P] using [subst_crossingBit]
  exact .andI (distance_radius_mono _ qzero _ V one D hV hD
    (show Γ ⊢[PRAAx] le ((length Q+two)*two*D) (one*V) by ipra_le! using [V]) out)
    (mask.eqTrans (pole_crosses J S X U hXS))

/-- The original three coarse side gaps suffice after adding the fixed pole.
The same exact clocks govern all occurrences, and the final occurrence has
sign minus one and a passing residue mask. -/
theorem scheduled_pole_residual (y h q J L H S X U E D z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le (two*X) S) (hlo : Γ ⊢[PRAAx] le S (num 4*X))
    (hUlo : Γ ⊢[PRAAx] le S U) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hE : Γ ⊢[PRAAx] le two E) (hD : Γ ⊢[PRAAx] le one D) :
    let R := principalRoots q J L
    let Q := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U Q
    let V := succ ((length Q+two)*two*D)
    let W := E+commonDenominator Q
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V Q
    let K := sampleClock C p B H J y h V Q S
    (Γ ⊢[PRAAx] heightGuard R S zero U one E) →
    (Γ ⊢[PRAAx] heightGuard R S U zero one E) →
    (Γ ⊢[PRAAx] realGuard R J X S one E) →
    (Γ ⊢[PRAAx] distanceBounded
      (correctedTableValue (clock C V+num 3) K y h J S X U A H Q (length R)) qzero one D ⋏
        (crossingBit J S X U (entry Q (length R)) ≐ one)) := by
  intro R Q B C V W p A K hb ht hl
  exact scheduled_pole_residual_at y h q J L H S X U E D z
    (meshFactor C p B H J y h V Q) K (clock C V) hy hh hq hL hH hS hX hlo hUlo hU hE hD
    (le_refl _) (le_refl _) (le_refl _) hb ht hl

/-- The original computed marks supply the coarse clearance at any
refinement and clocks paid by the principal contour schedule. -/
theorem computed_principal_pole_residual_at (y h q J L H Hleft D F K t : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hD : Γ ⊢[PRAAx] le one D) :
    let R := principalRoots q J L
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let leftScore := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let leftData := reportScoreData J Hleft R N chargeDenominator q pTop pBot
    let leftBudget := reportBudget chargeBody J Hleft R q
    let a := RetainedLeftMarkAggregate.findMark leftScore leftData J R N leftBudget
    let aTop := RetainedRadiusMark.radiusMark J R true
    let aBot := RetainedRadiusMark.radiusMark J R false
    let b := RetainedHorizontalMarkSearch.findMark q J R aTop aBot
    let S := meshDenominator N M
    let X := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let Q := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U Q
    let V := succ ((length Q+two)*two*D)
    let W := E+commonDenominator Q
    let p := kernelPrecision C y h W H V
    let A := F*commonDenominator Q
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V Q) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V Q S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      RetainedHorizontalPassingMark.accepts q J R aTop aBot b ⋏
      distanceBounded (correctedTableValue (t+num 3) K y h J S X U A H Q (length R)) qzero one D ⋏
      (crossingBit J S X U (entry Q (length R)) ≐ one)) := by
  intro R N M leftScore pTop pBot leftData leftBudget a aTop aBot b S X U E Q B C V W p A hF hK ht
  ipra_rcases computed_principal_left_mark q J Hleft L y h hq hL as ⟨l1, l2, l3⟩
  ipra_rcases actual_principal_mark q J L hq hL as ⟨h1, helig⟩
  ipra_rcases marked_height_guards q J R aTop aBot N h1 as ⟨g1, g2⟩
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hM := height_mesh_positive (Γ := Γ) R
  have hS : Γ ⊢[PRAAx] le one S := by
    dsimp only [S, meshDenominator]
    ipra_pos [hN, hM]
  have hX : Γ ⊢[PRAAx] le (two*X) S := by
    dsimp only [X, S, leftNumerator, meshDenominator]
    ipra_le! with [l1]
  have hUlo : Γ ⊢[PRAAx] le S U := by
    dsimp only [S, U, meshDenominator, heightNumerator]
    ipra_le! with [hJ]
  have hE : Γ ⊢[PRAAx] le two E := by
    dsimp only [E, safetyDenominator]
    ipra_le!
  have residual := scheduled_pole_residual_at y h q J L H S X U E D zero F K t hy hh hq hL hH
    hS hX (selected_left_at_least_quarter N M a) hUlo
    (selected_height_window J H N M b hJ hN hM h1 hWin).andE₂ hE hD hF hK ht g1 g2 l2
  exact .andI l1 (.andI h1 (.andI l3 (.andI helig.andE₂.andE₂ residual)))

/-- The computed marks pay their certificates and the scheduled principal pole residual is at most
`1/D`; the left score is read at height `Hleft` and the analytic chart at height `H`. -/
def ScheduledPoleResidual (Γ : List (Fm PTm n)) (y h q J L H Hleft D : PTm n) : Prop :=
    let R := principalRoots q J L
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let leftScore := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let leftData := reportScoreData J Hleft R N chargeDenominator q pTop pBot
    let leftBudget := reportBudget chargeBody J Hleft R q
    let a := RetainedLeftMarkAggregate.findMark leftScore leftData J R N leftBudget
    let aTop := RetainedRadiusMark.radiusMark J R true
    let aBot := RetainedRadiusMark.radiusMark J R false
    let b := RetainedHorizontalMarkSearch.findMark q J R aTop aBot
    let S := meshDenominator N M
    let X := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let Q := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U Q
    let V := succ ((length Q+two)*two*D)
    let W := E+commonDenominator Q
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V Q
    let K := sampleClock C p B H J y h V Q S
    Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      RetainedHorizontalPassingMark.accepts q J R aTop aBot b ⋏
      distanceBounded (correctedTableValue (clock C V+num 3) K y h J S X U A H Q (length R)) qzero one D ⋏
      (crossingBit J S X U (entry Q (length R)) ≐ one)

/-- The computed principal pole residual keeps the original left score
weight breakpoint independent of the analytic chart height. -/
theorem computed_principal_pole_residual_weight_height (y h q J L H Hleft D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hD : Γ ⊢[PRAAx] le one D) :
    ScheduledPoleResidual Γ y h q J L H Hleft D := by
  unfold ScheduledPoleResidual
  intro R N M leftScore pTop pBot leftData leftBudget a aTop aBot b S X U E Q B C V W p A K
  exact computed_principal_pole_residual_at y h q J L H Hleft D
    (meshFactor C p B H J y h V Q) K (clock C V) hy hh hq hL hJ hWin hH hD
    (le_refl _) (le_refl _) (le_refl _)

/-- Schedule the signed principal contour at both original computed cost marks. -/
theorem computed_principal_pole_residual (y h q J L H D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hD : Γ ⊢[PRAAx] le one D) :
    ScheduledPoleResidual Γ y h q J L H H D :=
  computed_principal_pole_residual_weight_height y h q J L H H D hy hh hq hL hJ hWin hH hD

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalScheduledPoleResidual
