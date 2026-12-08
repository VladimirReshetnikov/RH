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
    Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) w) (innerNumerator J) (num 128) := by
  have hA := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  have h16 : Γ ⊢[PRAAx] le one (num 16*anchor J) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 15)) hA
  have h64 : Γ ⊢[PRAAx] le one (num 64*anchor J) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hA
  have e16 := natEq (eq_add_of_le h16)
  have e64 := natEq (eq_add_of_le h64)
  have cap : Γ ⊢[PRAAx] le (monus (num 16*anchor J) one*num 64) (monus (num 64*anchor J) one*num 16) := by
    ipra_le 48 with 64*e16 - 16*e64
  exact equivalent_inner_radius J _
    (bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 15)) (Common.one_le_succ (num 63)) cap
      (chart_query_radius J S H j w hS hH hj hw))

/-- The raw reading of a point of a vertex chart satisfies the guard of the comparison between the
Taylor evaluator and the strided raw name, with the ordinate bound `H + 4`. -/
theorem vertex_source_guard (q ordinal J S H j w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let z := chartPoint (vertexCenter J S H j) w
    Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source q ordinal J (realNumerator (anchor J) z) (rawDen z)
      (imaginaryPositive z) (imaginaryNegative z) (rawDen z) (H+num 4) := by
  intro z
  have read := chart_readback J S H j w hS hH hj hw
  have hE : Γ ⊢[PRAAx] le one (rawDen z) := read.andE₁
  have hLeft : Γ ⊢[PRAAx] le (rawDen z) ((two*num 16)*realNumerator (anchor J) z) :=
    le_trans read.andE₂.andE₁
      (le_congr (one_mul _) (by ipra_ring)
        (mul_le_mul_right (num 16*realNumerator (anchor J) z) Common.one_le_two))
  have phase := chart_phase_bound J S H j w hS hH hj hw
  have hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal (realNumerator (anchor J) z) (rawDen z)
      (imaginaryPositive z) (imaginaryNegative z) (rawDen z) (H+num 4) (num 16) :=
    .andI hq (.andI ho (.andI hE (.andI hLeft (.andI hE (.andI phase (Common.one_le_succ (num 15)))))))
  exact .andI hRaw (bound_congr read.andE₂.andE₂.eqSymm (.eqRefl _) (.eqRefl _)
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
  let s : PTm n := num 26
  let prec : PTm n := two
  have guard : Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source q ordinal J a E p t E (H+num 4) :=
    vertex_source_guard q ordinal J S H j w hq ho hS hH hj hw
  have e : Γ ⊢[PRAAx] centeredQuery J a E p t E ≐ z :=
    (chart_readback J S H j w hS hH hj hw).andE₂.andE₂
  have hClock : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock prec) (succ k) := by
    have arithmetic : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock prec) (num 550) :=
      le_of_eq_add (d := num 5) (by unfold RetainedTaylorEvaluationName.clock prec; ipra_ring)
    exact le_trans (le_trans arithmetic hk) (le_succ_self k)
  have hV : Γ ⊢[PRAAx] le one (H+num 4) :=
    le_trans (Common.one_le_succ (num 3)) (le_add_left _ _)
  have hVs : Γ ⊢[PRAAx] le (H+num 4) (s+(H+num 4)) := le_add_left _ _
  have hStart : Γ ⊢[PRAAx] le (H+num 4) (q*(H+num 4)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (H+num 4) hq)
  have raw := strided_cap q ordinal a E p t E (H+num 4) (H+num 4) s guard.andE₁ (le_refl s) hV hVs hStart
  have hDist := scorer_against_raw_at q ordinal J k z prec s a E p t E (H+num 4) guard e
    (le_of_eq_add (d := num 24) (by dsimp only [prec,s]; ipra_ring)) hClock
  have hd : Γ ⊢[PRAAx] le (num 3) (unit prec) :=
    le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))
  have closeOne := GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (unit_positive prec) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm hd)
    hDist
  have source := norm_from_distance_same (le_refl one) closeOne raw
  exact bound_congr (.eqRefl _) (by unfold vertexBudget; ipra_ring) (.eqRefl _) source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVertexCapPoint
