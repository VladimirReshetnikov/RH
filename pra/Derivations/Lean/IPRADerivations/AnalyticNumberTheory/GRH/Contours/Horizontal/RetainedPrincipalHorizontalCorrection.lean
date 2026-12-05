import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportFoldBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedCorrectedContourEdges
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.PrincipalPoleContourGuards

/-! The regularizing pole on both horizontal edges of the marked principal report. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalHorizontalCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalFubini (column_entry)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product reciprocal)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianDominantPairAlgebra (radiusPoint)
open OneSidedReportScaleTerms (reportHT reportJT)
open PrincipalPoleContourGuards (pole pole_height_clearances)
open RetainedContourAppendPoint (appendPoint append_point_last)
open RetainedCorrectedContourEdges (corrected_appended_edge)
open RetainedHorizontalContourFold (queryRows query_lookup weightRows weight_lookup)
open RetainedHorizontalContourGeometry (rowCount top_span bottom_span)
open RetainedHorizontalMarkedResidual (height_mesh_positive)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalReportFoldBound (markedEdge principal_marked_edge_bound)
open RetainedHorizontalReturnedCost (horizontal_row_weight_bound)
open RetainedHorizontalSelectedDiskScorerCap (principalRoots)
open RetainedPrincipalCircleCap (actual_principal_mark)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourRootSum (rootContribution perRootFold rootCell foldData cell_at)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedSelectedSignedRectangleClock (selected_height_interval)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem report_height_positive (q y : PTm n) : Γ ⊢[PRAAx] le one (reportJT q y) :=
  le_trans (le_trans (Common.one_le_succ (num 9)) (le_add_left (num 10) (reportHT y))) (le_add_right _ _)

private theorem fixed_pole_horizontal_bound (p y h J S L U R : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hJ : Γ ⊢[PRAAx] le one J) (hS : Γ ⊢[PRAAx] le one S)
    (height : Γ ⊢[PRAAx] le (S*J) U) :
    let P := appendPoint R (pole J)
    let pos := if top then U else zero
    let neg := if top then zero else U
    let V := queryRows J S L pos neg
    let T := weightRows p y h S L pos neg
    Γ ⊢[PRAAx] bounded (rootContribution P V T (rowCount S L) (length R))
      (num 6*(pw (y+h) (num 3)+pw y (num 3))) (h*(J*J)) := by
  intro P pos neg V T
  let M := rowCount S L
  let C := num 3*(pw (y+h) (num 3)+pw y (num 3))
  let D := h*(J*J)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hh (positive_product _ _ hJ hJ)
  have hE := positive_product _ _ hS hD
  have raw : Γ ⊢[PRAAx] bounded (rootContribution P V T M (length R)) (M*C) (S*D) := by
    refine GaussianUniformFiniteSumBound.uniform_sum_bound _ _ _ _ _ hE (.allI (.impI ?_))
    let s (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := lt j (s M) :: Γ.map Fm.shift
    have live : Δ ⊢[PRAAx] lt j (rowCount (s S) (s L)) := by
      simpa only [Δ,s,M,Syn.shift,RetainedHorizontalContourGeometry.subst_rowCount] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt j (s M))
    have hs : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
    have hU : Δ ⊢[PRAAx] le (s S*s J) (s U) := by
      simpa only [Δ,s,Syn.shift,PTm.subst_mul] using (Order.shift_le height).wk (ψ := lt j (s M))
    have gap := pole_height_clearances (Γ := Δ) (s J) (s S) (s U) one
      (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left (s S) (Order.shift_one_le hJ).wk)) hU) (le_refl one)
    have span : Δ ⊢[PRAAx] LeanProofs.IPRA.Probability.Variance.ad (s pos) (s neg) ≐ s U := by
      cases top
      · simpa [pos,neg,s,Syn.shift,PTm.subst_zero] using (bottom_span (Γ := Δ) (s U))
      · simpa [pos,neg,s,Syn.shift,PTm.subst_zero] using (top_span (Γ := Δ) (s U))
    have floor := le_congr (.eqRefl _) span.eqSymm hU
    have dist : Δ ⊢[PRAAx] GaussianRationalLowerBounds.lower
        (qsub (RetainedHorizontalContourGeometry.centered (s J) (s L+j) (s S) (s pos) (s neg)) (pole (s J))) one one := by
      apply RetainedHorizontalContourClearance.factor_lower _ _ _ _ _ _ _ _ hs (le_refl one)
      cases top
      · simpa [pos,neg,s,Syn.shift,PTm.subst_zero] using gap.andE₂
      · simpa [pos,neg,s,Syn.shift,PTm.subst_zero] using gap.andE₁
    have recip := inverse_bound _ one one (le_refl one) (le_refl one) dist
    have w := horizontal_row_weight_bound (s p) (s y) (s h) (s L+j) (s S) (s J) (s pos) (s neg)
      (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk hs (Order.shift_one_le hJ).wk floor
    let P' := appendPoint (s R) (pole (s J))
    let V' := queryRows (s J) (s S) (s L) (s pos) (s neg)
    let T' := weightRows (s p) (s y) (s h) (s S) (s L) (s pos) (s neg)
    have read := (column_entry (Γ := Δ) rootCell j (length (s R)) (foldData P' V' T')).eqTrans
      (cell_at P' V' T' j (length (s R)))
    have loc := qsub_congr (query_lookup (s J) (s S) (s L) (s pos) (s neg) j live)
      (append_point_last (s R) (pole (s J)))
    have recRead : Δ ⊢[PRAAx] reciprocal (qsub
        (entry V' j)
        (entry P' (length (s R)))) ≐
        reciprocal (qsub (RetainedHorizontalContourGeometry.centered (s J) (s L+j) (s S)
          (s pos) (s neg)) (pole (s J))) := by
      ipra_congr (reciprocal (var 0) : PTm 1) with [loc]
    have look := qmul_congr (weight_lookup (s p) (s y) (s h) (s S) (s L) (s pos) (s neg) j live)
      recRead
    have den := (Order.shift_one_le hE).wk (ψ := lt j (s M))
    have den' : Δ ⊢[PRAAx] le one (s S*(s h*(s J*s J))) := by
      simpa only [Δ,s,Syn.shift,PTm.subst_mul,D] using den
    have prod := bounded_product _ _ _ _ _ _ den' (le_refl one) w recip
    have out := bound_congr (read.eqTrans look).eqSymm (Common.mul_one_right _) (Common.mul_one_right _) prod
    simpa only [Δ,s,Syn.shift,P,P',V,V',T,T',C,D,subst_pairT,subst_length,PTm.subst_mul,PTm.subst_add,
      PTm.subst_num,PTm.subst_succ,PTm.subst_zero,pw,subst_ap2,RetainedRightContourRootSum.subst_foldData,
      RetainedContourAppendPoint.subst_appendPoint,PrincipalPoleContourGuards.subst_pole,
      RetainedHorizontalContourFold.subst_queryRows,RetainedHorizontalContourFold.subst_weightRows] using out
  have pay : Γ ⊢[PRAAx] le ((M*C)*D)
      ((num 6*(pw (y+h) (num 3)+pw y (num 3)))*(S*D)) := by
    have mesh : Γ ⊢[PRAAx] le M (two*S) := GaussianRationalMonicReconstruction.monus_le_left _ _
    exact le_congr (.eqRefl _) (by unfold C; ipra_ring) (mul_le_mul_right D (mul_le_mul_right C mesh))
  exact bounded_radius_mono _ _ _ _ _ hE hD pay raw

private theorem pole_payment (q y : PTm n) (hh : Γ ⊢[PRAAx] le one (reportHT y)) :
    let J := reportJT q y
    let h := reportHT y
    Γ ⊢[PRAAx] le (num 8*(num 6*(pw (y+h) (num 3)+pw y (num 3)))) (h*(J*J)) := by
  intro J h
  let Q := q+num 20
  let Y := pw (y+h+one) (num 3)
  have hQ : Γ ⊢[PRAAx] le one Q := le_trans (Common.one_le_succ (num 19)) (le_add_left _ _)
  have hQ₂ : Γ ⊢[PRAAx] le one (pw Q two) := BlockChain.one_le_pw' hQ two
  have z₁ : Γ ⊢[PRAAx] le (pw (y+h) (num 3)) Y := pw_le_pw _ (le_add_right _ _)
  have z₂ : Γ ⊢[PRAAx] le (pw y (num 3)) Y :=
    le_trans (pw_le_pw _ (le_add_right _ _)) z₁
  have numerator : Γ ⊢[PRAAx] le (num 8*(num 6*(pw (y+h) (num 3)+pw y (num 3)))) (num 96*Y) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 48) (add_le_add₂ z₁ z₂))
  have h96 : Γ ⊢[PRAAx] le (num 96) (num 1000000) := le_of_eq_add (d := num 999904) (by ipra_ring)
  have scaled : Γ ⊢[PRAAx] le (num 96*Y) (num 1000000*pw Q two*Y) :=
    le_trans (mul_le_mul_right Y h96) (le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (num 1000000*Y) hQ₂))
  have cap : Γ ⊢[PRAAx] le (num 1000000*pw Q two*Y) J :=
    le_congr (congrMul (congrMul (pw_numeral 10 6) (.eqRefl _)) (.eqRefl _)) (.eqRefl _)
      (le_add_left _ _)
  have hJ := report_height_positive (Γ := Γ) q y
  have larger : Γ ⊢[PRAAx] le J (h*(J*J)) := le_congr (one_mul J) (mul_assoc h J J)
    (mul_le_mul_right J (positive_product _ _ hh hJ))
  exact le_trans numerator (le_trans scaled (le_trans cap larger))

/-- The actual corrected principal horizontal edge has norm at most one
half, including the sign change for the appended regularizing pole. -/
theorem principal_corrected_marked_edge_bound (p q y cut N a A : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one (reportHT y))
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] le (num 8) cut)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N) :
    let J := reportJT q y
    let h := reportHT y
    let R := principalRoots q J cut
    let P := appendPoint R (pole J)
    let Q := reportHeightDivisions R
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let pos := if top then U else zero
    let neg := if top then zero else U
    let V := queryRows J S L pos neg
    let T := weightRows p y h S L pos neg
    let M := rowCount S L
    Γ ⊢[PRAAx] bounded (qsub (perRootFold P V T M)
      (qmul (radiusPoint two one) (rootContribution P V T M (length R)))) (num 4) (num 8) := by
  intro J h R P Q b S L U pos neg V T M
  let D := h*(J*J)
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hJ := report_height_positive (Γ := Γ) q y
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hh (positive_product _ _ hJ hJ)
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA
    (positive_product _ _ (positive_product _ _ h8 hN) (height_mesh_positive R))
  have mark : Γ ⊢[PRAAx] le b Q := (actual_principal_mark q J cut hq hl).andE₁
  have height : Γ ⊢[PRAAx] le (S*J) U :=
    le_congr (mul_assoc A (meshDenominator N Q) J).eqSymm (.eqRefl _)
      (mul_le_mul_left A (selected_height_interval J N Q b mark).andE₁)
  let c := rootContribution P V T M (length R)
  let f := perRootFold R V T M
  have fcap : Γ ⊢[PRAAx] bounded f (num 3) (num 8) :=
    principal_marked_edge_bound p q y cut N a A top hy hh hq hl hA hN ha
  have cost := fixed_pole_horizontal_bound p y h J S L U R top hy hh hJ hS height
  have pay : Γ ⊢[PRAAx] le ((num 6*(pw (y+h) (num 3)+pw y (num 3)))*num 8) (one*D) :=
    le_congr (by ipra_ring) (one_mul D).eqSymm (pole_payment q y hh)
  have cap : Γ ⊢[PRAAx] bounded c one (num 8) :=
    bounded_radius_mono _ _ _ _ _ hD h8 pay cost
  exact bound_congr (corrected_appended_edge R (pole J) V T M).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_sum_same f _ (num 3) one (num 8) h8 fcap (bounded_negative c one _ h8 cap))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalHorizontalCorrection
