import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedNonprincipalCircleCap
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryPhase

/-!
# The scheduled retained Taylor table on the disk of a vertex chart

Fix a modulus `q ≥ 1`, a retained ordinal `b < count q`, the report anchor `J`, a stage `k ≥ 550`,
a grid denominator `S ≥ 1`, a height `H ≤ J + 8` and a row `j ≤ 2HS`. Let `c` be the point of real
part two on the ordinate `j/S − H` of the row (`CountedDiskPrincipalTaylorChart.vertexCenter`), and
let `T` be the scheduled Taylor table of the `b`-th retained nonprincipal packet at stage `k + 1`
(`RetainedHorizontalNonprincipalChart.sourceTable`).

* `chart_inner_disk`: every point `z = c + (15/8) w` with `|w| ≤ 1` lies in the inner disk of the
  Taylor evaluator, `|z − anchor| ≤ anchor − 1/64`. (The existing bound is `anchor − 1/16`.)
* `vertex_source_guard`: such a point, read in the arguments of the raw Dirichlet evaluator by
  `CountedDiskPrincipalBoundaryCoordinates.chart_readback` (real numerator `a` over the raw
  denominator `E`, signed imaginary numerators over `E`), satisfies the guard
  `RetainedFullReportEvaluatorAgreement.source` with the ordinate bound `H + 4`: its real part is
  at least `1/16 ≥ 1/32`, and its imaginary part is at most `H + 4` in modulus.
* `vertex_scorer_cap_at`: `|T(c + (15/8) w)| ≤ 3 + q (196 H + 1104)` for every `|w| ≤ 1`.

The last statement is the retained counterpart, on the vertex charts, of
`RetainedNonprincipalCircleCap.bin_scorer_cap_at` on the horizontal charts of radius `63/32`. It
combines the cap `2 + 64 q (3R + 5) + 4 q V` of the strided raw name
(`RetainedNonprincipalCircleCap.strided_cap`, at `R = V = H + 4`) with the distance `3/4` between
the scheduled table and that name (`RetainedHorizontalNonprincipalChart.scorer_against_raw_at`).

Nothing is assumed beyond the hypotheses listed in each signature; no analytic input remains open
in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVertexCapPoint

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative chart_readback)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalBoundaryPhase (chart_phase_bound)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedFullReportEvaluatorAgreement (rawData)
open RetainedHorizontalNonprincipalChart (sourceTable scorer_against_raw_at)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedNonprincipalCircleCap (strided_cap)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bound of the scheduled table on a vertex chart: `3 + q (196 H + 1104)`. -/
def vertexBudget (q H : PTm n) : PTm n := num 3+q*(num 196*H+num 1104)

ipra_subst vertexBudget [PTm.subst_num]

/-- Every point of a vertex chart lies in the inner disk of the Taylor evaluator. -/
theorem chart_inner_disk (J S H j w : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) w) (innerNumerator J) (num 128) :=
  let hA := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  equivalent_inner_radius J _
    (bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 15)) (Common.one_le_succ (num 63))
      (by
        have e16 := natEq (eq_add_of_le (show Γ ⊢[PRAAx] le one (num 16*anchor J) by ipra_le 16 * sl hA + 15))
        have e64 := natEq (eq_add_of_le (show Γ ⊢[PRAAx] le one (num 64*anchor J) by ipra_le 64 * sl hA + 63))
        ipra_le 48 with 64*e16 - 16*e64)
      (chart_query_radius J S H j w hS hH hj hw))

/-- The raw reading of a point of a vertex chart satisfies the guard of the comparison between the
Taylor evaluator and the strided raw name, with the ordinate bound `H + 4`. -/
theorem vertex_source_guard (q ordinal J S H j w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let z := chartPoint (vertexCenter J S H j) w
    Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source q ordinal J (realNumerator (anchor J) z) (rawDen z)
      (imaginaryPositive z) (imaginaryNegative z) (rawDen z) (H+num 4) :=
  let z := chartPoint (vertexCenter J S H j) w
  let read := chart_readback J S H j w hS hH hj hw
  .andI (.andI hq (.andI ho (.andI read.andE₁ (.andI
      (by ipra_le sl read.andE₂.andE₁ + 16 * 𝔞 (realNumerator (anchor J) z))
      (.andI read.andE₁ (.andI (chart_phase_bound J S H j w hS hH hj hw) (Common.one_le_succ (num 15))))))))
    (bound_congr read.andE₂.andE₂.eqSymm (.eqRefl _) (.eqRefl _)
      (chart_inner_disk J S H j w hS hH hj hw))

/-- **The scheduled retained table on a vertex chart.** For `|w| ≤ 1` the scheduled Taylor table
of the `ordinal`-th retained packet is bounded by `3 + q (196 H + 1104)` at `c + (15/8) w`. -/
theorem vertex_scorer_cap_at (q ordinal J S H j k w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (evaluate (sourceTable q ordinal J k) (chartPoint (vertexCenter J S H j) w))
      (vertexBudget q H) one := by
  let z := chartPoint (vertexCenter J S H j) w
  let E := rawDen z
  let a := realNumerator (anchor J) z
  let p := imaginaryPositive z
  let t := imaginaryNegative z
  have guard := vertex_source_guard q ordinal J S H j w hq ho hS hH hj hw
  have raw := strided_cap q ordinal a E p t E (H+num 4) (H+num 4) (num 26) guard.andE₁ (le_refl _)
    (by ipra_le 𝔞 H + 3) (le_add_left _ _) (by ipra_le sl hq * (𝔞 H + 4))
  have hDist := scorer_against_raw_at q ordinal J k z two (num 26) a E p t E (H+num 4) guard
    (chart_readback J S H j w hS hH hj hw).andE₂.andE₂ (by ipra_le 24)
    (by unfold RetainedTaylorEvaluationName.clock; ipra_le sl hk + 6)
  have closeOne := GaussianRationalDistanceOrder.distance_radius_mono _ _ (num 3) (unit two) one one
    (unit_positive two) (le_refl one)
    (by have h4 := natEq (show Γ ⊢[PRAAx] unit two ≐ num 4 from pw_numeral 2 2); ipra_le 1 with h4)
    hDist
  exact bound_congr (.eqRefl _) (by unfold vertexBudget; ipra_ring) (.eqRefl _)
    (norm_from_distance_same (le_refl one) closeOne raw)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVertexCapPoint
