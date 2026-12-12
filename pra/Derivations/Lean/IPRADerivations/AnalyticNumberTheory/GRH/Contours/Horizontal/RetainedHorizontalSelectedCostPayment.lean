import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCostAggregation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge

/-! Transport the selected occurrence cost comparison to the original
common rectangle, preserving its stored root mask and refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedCostPayment

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedHorizontalCostBudget (costScore costLimit)
open RetainedHorizontalCostFold (diskCount sideTotal)
open RetainedHorizontalMarkSearch (findMark find_mark_accepted)
open RetainedHorizontalPassingMark (accepts quadratureCount valueRounding)
open RetainedHorizontalReportCharge (denominator lowerNumerator upperNumerator denominator_positive)
open RetainedHorizontalReportCostAggregation (marked_selected_cost_le_report)
open RetainedHorizontalReturnedCost (selectedPoleCost)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourFold (queryRows)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator count_le_common_charge)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original accepted score pays either marked sum of rounded costs,
with the exact common outward-rounded logarithmic charge. -/
theorem report_side_cost_le (q J R a c b : PTm n) (top : Bool)
    (accepted : Γ ⊢[PRAAx] accepts q J R a c b) :
    let m := if top then a else c
    let Q := quadratureCount R
    let W := valueRounding R
    Γ ⊢[PRAAx] le (chargeDenominator*sideTotal J R m b Q W top)
      (num 4115*Q*W*chargeNumerator q J) := by
  intro m Q W
  let P : PTm n := chargeDenominator
  let B := denominator q J P
  let L := lowerNumerator q J P
  let U := upperNumerator q J P
  let V := chargeNumerator q J
  let G := safetyDenominator R
  let csum := diskCount J R a true+diskCount J R c false
  let T := sideTotal J R a b Q W true+sideTotal J R c b Q W false
  let s := sideTotal J R m b Q W top
  have hB : Γ ⊢[PRAAx] le one B := denominator_positive q J P (by ipra_pos)
  have split : Γ ⊢[PRAAx] le s T := by
    cases top
    · exact le_add_left _ _
    · exact le_add_right _ _
  have score : Γ ⊢[PRAAx] le (costScore Q W G B U csum T) (costLimit Q W L) := accepted
  dsimp only [costScore, costLimit] at score
  have h28 : Γ ⊢[PRAAx] le (num 28*(B*s)) (num 28*(num 4115*Q*W*L)) := by
    ipra_le! with [mul_le_mul_left (num 28*B) split, score] using [B, U, G, csum, T, L, s, Q, W]
  have unscaled := Common.mul_cancel_le (by ipra_pos) h28
  have below : Γ ⊢[PRAAx] le L U := by
    dsimp only [U, upperNumerator]
    ipra_le!
  have round : Γ ⊢[PRAAx] lt (P*U) (B*V) := Division.lt_mul_succ_quo (Common.pos_of_one_le hB)
  have hPV : Γ ⊢[PRAAx] le (P*L) (B*V) := by ipra_le! with [mul_le_mul_left P below, round]
  exact Common.mul_cancel_le hB
    (by ipra_le! with [mul_le_mul_left P unscaled, mul_le_mul_left (num 4115*Q*W) hPV] using [P])

/-- The rounded cost of the selected occurrences on either actual
refined horizontal edge is paid by the original report score and count. -/
theorem marked_selected_cost_paid (q J R N a atop abot A : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R))
    (hc : let m := if top then atop else abot
      Γ ⊢[PRAAx] le (denominator q J (num 16)*diskCount J R m top) (num 45*upperNumerator q J (num 16))) :
    let b := findMark q J R atop abot
    let m := if top then atop else abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let V := queryRows J S L (if top then U else zero) (if top then zero else U)
    let W := valueRounding R
    Γ ⊢[PRAAx] le (chargeDenominator*selectedPoleCost J R m V (rowCount S L) W (safetyDenominator R) top)
      (num 7360*S*W*chargeNumerator q J) := by
  intro b m M S L U V W
  let Q := quadratureCount R
  let X := chargeNumerator q J
  let D := diskCount J R m top
  let T := sideTotal J R m b Q W top
  have hw : Γ ⊢[PRAAx] le one W := by ipra_pos
  have side := report_side_cost_le q J R atop abot b top (find_mark_accepted q J R atop abot hb).andE₂.andE₂
  have cnt := count_le_common_charge q J D hc
  have both : Γ ⊢[PRAAx] le (chargeDenominator*(T+Q*(two*D))) (num 4205*Q*W*X) := by
    ipra_le! with [side, cnt, hw]
  have qRead := RetainedHorizontalCostGridBounds.quadrature_count_eq_height_divisions (Γ := Γ) R
  have mid : Γ ⊢[PRAAx] le (chargeDenominator*((num 7*(A*two*N))*(T+Q*(two*D))))
      (num 7360*S*W*chargeNumerator q J) := by
    ipra_le! with [mul_le_mul_left (num 7*(A*two*N)) both, qRead] using [S, meshDenominator, Q, M, X]
  exact le_trans (mul_le_mul_left chargeDenominator
    (marked_selected_cost_le_report q J R N a m atop abot A top hA hN hL hb)) mid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedCostPayment
