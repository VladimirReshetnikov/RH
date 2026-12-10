import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueMargin

/-!
# A stage-uniform lower bound of the stored principal table in a strip about `Re s = 1`

Notation. `q ≥ 1`, `L ≥ 8`, `J` arbitrary terms, `T = source q J (reportSplitStage q J L + 1)` the
stored table of `(s − 1)·L(s, χ₀)` in the chart anchored at `J`, `k_1 = prescribedStage q J L`.
`centeredVertex J S H i j` is the chart point of `s = i/S + (j/S − H)·√−1` (`S ≥ 1`, box height
`H ≤ J + 12`); `height i S = |i − S|`. Stage-free terms in `q`, `J`, `H`:

    `R = CountedDiskPrincipalOrdinateBand.rate q J = 16·q·(valueCap q J + 1)`,
    `E = PrincipalPrescribedOrdinateCenter.denominator q J H R`,
    `lineDenominator q J H = E + 12·q`,
    `stripWidth q J H = lineDenominator q J H · (valueCap q J + 1)`.

## Results

* `row_distance`: `|centeredVertex J S H i j − centeredVertex J S H S j| ≤ |i − S|/S` (two vertices
  of one row at one denominator).
* `line_lower` (**the line `Re s = 1`, at vertices, every ordinate of the box**):

      `|T(centeredVertex J S H S j)| ≥ 3/lineDenominator q J H`

  under `cost q J · E ≤ 2^(k_1)` (`pay`). This is `RHLargeValueMargin.margin_lower` for an arbitrary
  vertex of the line instead of the margin point of a chart point: for `|t| ≥ 1/R` it is
  `CountedDiskPrincipalOrdinateBand.stored_lower_extended`, for `|t| ≤ 1/R` it is
  `CountedDiskPrincipalUniformPole.stored_lower`.
* `strip_lower` (**the strip `|Re s − 1| ≤ 1/stripWidth`**): for a vertex with `S ≤ 2i`, `i ≤ 4S`
  and `stripWidth q J H · |i − S| ≤ S`,

      `|T(centeredVertex J S H i j)| ≥ 2/lineDenominator q J H`

  under the same `pay` (the Lipschitz bound `PrincipalRightUniformDerivative.scheduled_distance`
  with the stage-free constant `valueCap q J`).

The constants do not contain `L`; `pay` is a LOWER bound on the stage.

Not proved here: nothing is assumed beyond the displayed hypotheses. The half-width
`1/stripWidth` is the radius that the Lipschitz constant pays against `3/lineDenominator`; it is
not the radius `1/width q J H R` of `stored_lower_extended` (the two differ by the term `12·q` and
the factor `8`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorLine

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open ComplexLogarithmRemainder (code normSq normSq_eval re im eval_re_code eval_im_code)
open CountedDiskPrincipalOrdinateBand (width rate stored_lower_extended)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded qsub_represents)
open GaussianRootAlgebra (re_sub im_sub)
open PrincipalPoleOrdinateFloor (height)
open PrincipalPrescribedOrdinateCenter (denominator)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (innerNumerator valueCap scheduled_distance)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap_extended)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open RHLargeValueMargin (axis_at_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The denominator of the floor on the line one: `E + 12·q`. -/
def lineDenominator (q J H : PTm n) : PTm n := denominator q J H (rate q J)+num 12*q

/-- The inverse half-width of the strip about the line one. -/
def stripWidth (q J H : PTm n) : PTm n := lineDenominator q J H*succ (valueCap q J)

theorem line_denominator_positive (q J H : PTm n) : Γ ⊢[PRAAx] le one (lineDenominator q J H) :=
  le_trans (Common.one_le_succ _ : Γ ⊢[PRAAx] le one (denominator q J H (rate q J)))
    (le_add_right _ _)

theorem strip_width_positive (q J H : PTm n) : Γ ⊢[PRAAx] le one (stripWidth q J H) :=
  positive_product _ _ (line_denominator_positive q J H) (Common.one_le_succ _)

/-- **Two vertices of one row.** `|centeredVertex J S H i j − centeredVertex J S H S j| ≤
|i − S|/S`. -/
theorem row_distance (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J S H i j) (centeredVertex J S H S j)
      (height i S) S := by
  let G := vertexNumerator J S H i j
  let V := vertexNumerator J S H S j
  let W := GaussianRootAlgebra.sub G V
  have exReal : ZT.toZ Γ (re W) = ZT.toZ Γ (⟨i,S⟩ : ZT n) := by
    rw [re_sub]
    dsimp only [G,V,vertexNumerator]
    rw [eval_re_code,eval_re_code]
    dsimp only [ZT.toZ]
    ipra_simps
    ring
  have exImag : ZT.toZ Γ (im W) = 0 := by
    rw [im_sub]
    dsimp only [G,V,vertexNumerator]
    rw [eval_im_code,eval_im_code]
    dsimp only [ZT.toZ]
    ring
  have ex : Γ ⊢[PRAAx] normSq W ≐ height i S*height i S := by
    apply deriveNat
    dsimp only [height]
    rw [normSq_eval (Γ := Γ) W,zabs_sq (⟨i,S⟩ : ZT n),exReal,exImag]
    ring
  exact bounded_of_same_denominator hS
    (qsub_represents _ _ G V S hS (centered_vertex_represents J S H i j hS)
      (centered_vertex_represents J S H S j hS))
    (le_congr ex.eqSymm (.eqRefl _) (le_refl _))

/-- **The floor on the line one, at a vertex.** `|T(1 + it)| ≥ 3/(E + 12q)` at every vertex of
the line at an ordinate of the box of height `H ≤ J + 12`, under the stage payment. -/
theorem line_lower (q J L S H j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*
      denominator q J H (rate q J)) (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L)))
      (centeredVertex J S H S j)) (num 3) (lineDenominator q J H) := by
  let R := rate q J
  let Y := height j (S*H)
  let w := centeredVertex J S H S j
  let E := denominator q J H R
  let D := width q J H R
  let C := CountedDiskPrincipalUniformPole.denominator q J
  let pole := centeredVertex J one zero one zero
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hC : Γ ⊢[PRAAx] le one C :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ _) hq) (Common.one_le_succ _)
  have hR : Γ ⊢[PRAAx] le one R :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ _) hq) (Common.one_le_succ _)
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ _) hE) (Common.one_le_succ _)
  have hF : Γ ⊢[PRAAx] le one (E+num 12*q) := le_trans hE (le_add_right _ _)
  have cw : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have inner : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap_extended J S H S j hS (by ipra_le!) (by ipra_le!)
      (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm _ _)) hj) hH
  show Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) w) (num 3)
    (E+num 12*q)
  refine (le_total (R*Y) S).orE ?_ ?_
  · exact lower_weaken _ (num 3) (E+num 12*q) two (num 8*q) hF.wk
      (positive_product _ _ (Common.one_le_succ (num 7)) hq).wk (by ipra_le!)
      (CountedDiskPrincipalUniformPole.stored_lower q J L w hq.wk hL.wk inner.wk cw.wk
        (distance_radius_mono w pole one R one C hR.wk hC.wk
          (by ipra_le! using [R, C, rate, CountedDiskPrincipalUniformPole.denominator])
          (axis_at_row J S H j R hS.wk hR.wk Prf.hyp0)))
  · exact lower_weaken _ (num 3) (E+num 12*q) (num 3) E hF.wk hE.wk (by ipra_le!)
      (stored_lower_extended q J L S H j R w hq.wk hL.wk hS.wk hR.wk hj.wk hH.wk Prf.hyp0
        pay.wk cw.wk (distance_radius_mono w w zero D one D hD hD (by ipra_le!)
          (GaussianRationalPowerDifference.distance_refl_zero w D hD)).wk)

/-- **The floor in the strip about the line one.** At a vertex with `1/2 ≤ Re s ≤ 4`,
`|Im s| ≤ H ≤ J + 12` and `|Re s − 1| ≤ 1/stripWidth q J H`:
`|T(z)| ≥ 2/lineDenominator q J H`, under the stage payment of the line. -/
theorem strip_lower (q J L S H i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (near : Γ ⊢[PRAAx] le (stripWidth q J H*height i S) S)
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*
      denominator q J H (rate q J)) (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L)))
      (centeredVertex J S H i j)) two (lineDenominator q J H) := by
  let k := succ (reportSplitStage q J L)
  let z := centeredVertex J S H i j
  let w := centeredVertex J S H S j
  let M := lineDenominator q J H
  let Wd := stripWidth q J H
  let V := valueCap q J
  have hM : Γ ⊢[PRAAx] le one M := line_denominator_positive q J H
  have hW : Γ ⊢[PRAAx] le one Wd := strip_width_positive q J H
  have hj' : Γ ⊢[PRAAx] le j (two*(H*S)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm _ _)) hj
  have cz : Γ ⊢[PRAAx] canonical z :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have cw : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have inZ : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap_extended J S H i j hS hl hr hj' hH
  have inW : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap_extended J S H S j hS (by ipra_le!) (by ipra_le!) hj' hH
  have dist : Γ ⊢[PRAAx] distanceBounded z w one Wd :=
    distance_radius_mono z w (height i S) S one Wd hS hW
      (le_congr (mul_comm _ _) (one_mul S).eqSymm near) (row_distance J S H i j hS)
  have move := scheduled_distance q J k z w Wd hq inZ inW cz cw hW
    (GaussianRationalDistanceOrder.distance_symmetric z w one Wd hW dist)
  have payMove : Γ ⊢[PRAAx] le (V*M) (one*Wd) := by
    dsimp only [Wd, stripWidth, V, M]
    ipra_le sl (zero_le (lineDenominator q J H))
  have ref : Γ ⊢[PRAAx] lower (evaluate (source q J k) w) (two+one) M :=
    lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (line_lower q J L S H j hq hL hS hj hH pay)
  exact lower_after_error _ _ two one M (le_refl one) hM ref
    (distance_radius_mono _ _ _ _ one M hW hM payMove move)

#print axioms row_distance
#print axioms line_lower
#print axioms strip_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorLine
