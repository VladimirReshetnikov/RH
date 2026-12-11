import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalUniformBoundary
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRootCount
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-!
# The counted margin of the principal table at a chart point, at the stage of any length term

The lower-bound mechanism of the cut transfer (`CutTransferCut.LowerAwayFromRoots`): a lower bound
of the table of the higher stage at a point with no root of its split nearby. The tree has one such
bound, the counted margin (`CountedDiskMarginArithmetic.original_polynomial_margin`). Its inputs are
derived in the tree, but assembled only at the grid vertices of the report and with the separation
exponent `separationPrecision L` (`CountedDiskPrincipalActualRemainder.actual_raw_margin`). This
module assembles them at an arbitrary canonical chart point and with a free separation exponent.

Notation, for a modulus `q`, a cutoff `y`, a length term `L` and a row `j`: `J = reportJT q y`,
`H = J + 8`, `V = denominatorT q L H (resolutionT q L H)` the mesh of the length term,
`t = reportSplitStage q J L` its stage, `c = vertexCenter J V H j` the point of real part two on the
ordinate of the row, `w ↦ chartPoint c w = c + (15/8)·w` the chart, `P = reference q J t c` the
returned split on the chart, `R = selectedRoots q J t c` its roots of chart radius at most `14/15`,
`β = majorantBits q J`.

## Results

* `counted_chart_lower`: for a canonical `w` with `|w| ≤ 4/5` and a row `j ≤ 2·H·V`, if every
  selected root is at chart distance at least `1/2^g` from `w` (`rootGuard R (length R) w 2^g`), then

      `|P(w)| ≥ 1/2^(β·(13 + 11·(g+1)))`.

  The exponent does not depend on `L`. Hypotheses: `1 ≤ q`, `100 ≤ y`, `8 ≤ L`. The circle cap, the
  root count `length R ≤ 11β`, the remainder margin and the factorization are derived
  (`CountedDiskPrincipalUniformBoundary.circle_cap`, `CountedDiskBlaschkeCount.count_of_center_with_reserve`,
  `CountedDiskPrincipalActualRemainder.actual_report_margin`,
  `CountedDiskPrincipalSelectedFactors.selected_factorization`).
* `counted_table_lower`: the same for the table itself at the point `z = chartPoint c w`:
  `|source q J (t+1) (z)| ≥ x/(2^E·2^(2(t+1)))` for every `x` with `x + 2^E ≤ 2^(2(t+1))`,
  `E = β·(13 + 11·(g+1))` (the split error `1/2^(2(t+1))` of
  `PrincipalTaylorSplitValueError.scheduled_inner_error` is subtracted). With `2^E·2 ≤ 2^(2(t+1))`
  and `x = 2^(2(t+1)) − 2^E` this is at least `1/2^(E+1)`.

Not proved here, and needed to obtain `CutTransferCut.LowerAwayFromRoots` from
`counted_table_lower`:

* the covering: a crossed root `r` of the pinned stage as `chartPoint c w` for a row `j ≤ 2·H·V` of
  the mesh of `L` and a canonical `w` with `|w| ≤ 4/5` (the rows of the existing derivations are
  those of grid vertices; `CountedDiskPrincipalTaylorChart.vertex_query_bound` covers only the points
  on the ordinate of the centre);
* the root guard in the chart from the separation in the plane: `rootGuard R (length R) w 2^g` from
  `TubeMarksNodes.factorsApart (PrincipalTaylorSplit.roots q J t) (chartPoint c w) a G`
  (a selected root is an exact zero of `P`, `CountedDiskPrincipalRootSeparation.selected_reference_zero`,
  but no lemma returns the entry of the root list that it normalizes).

The stage is that of a length term, `t = reportSplitStage q J L`, with the only condition `8 ≤ L`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCounted

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (canonical evaluate qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open CountedDiskBlaschkeCount (count_of_center_with_reserve)
open CountedDiskBlaschkeRemainderPolynomial (remainder_factorization)
open CountedDiskMarginArithmetic (original_polynomial_margin)
open CountedDiskPrincipalActualRemainder (remainder remainder_length actual_margin_at_reserve)
open CountedDiskPrincipalBoundaryPhase (chart_query_anchor)
open CountedDiskPrincipalRemainderUpperTransfer (reserve_at_report)
open CountedDiskPrincipalSelectedFactors (selectedRoots outwardRoots outsidePolynomial outside_length
  selected_root_radii selected_factorization)
open CountedDiskPrincipalSplitCenter (reference_center_lower report_split_success)
open CountedDiskPrincipalSplitChart (reference reportSplitStage reference_value)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskPrincipalUniformBoundary (circle_cap)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedDiskUnitCenteredMean (center_upper)
open CountedGridResolutionTerm (majorantT resolutionT)
open OneSidedReportScaleTerms (reportJT)
open PrincipalRightGridFormula (denominatorT denominator_positive)
open PrincipalTaylorPrescribedBudget (majorantBits)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The counted chart margin at any chart with at least 89 majorant bits. -/
theorem counted_chart_lower_at_reserve (q J L j w g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hβ : Γ ⊢[PRAAx] le (num 89) (majorantBits q J)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (num 4) (num 5)) :
    let H := J+num 8
    let V := denominatorT q L H (resolutionT q L H)
    let t := reportSplitStage q J L
    let c := vertexCenter J V H j
    let R := selectedRoots q J t c
    (Γ ⊢[PRAAx] le j (two*H*V)) →
    (Γ ⊢[PRAAx] rootGuard R (length R) w (unit g)) →
    (Γ ⊢[PRAAx] lower (evaluate (reference q J t c) w) one
      (unit (majorantBits q J*(num 13+num 11*succ g)))) := by
  intro H V t c R hj guard
  let U := outwardRoots q J t c
  let C := outsidePolynomial q J t c
  let G := remainder q J t c
  let M := majorantT q H
  let β := majorantBits q J
  have hV : Γ ⊢[PRAAx] le one V := denominator_positive q L H (resolutionT q L H) hq
    (le_trans (Common.one_le_succ (num 7)) hL) (unit_positive _)
  have hs := report_split_success q J L hq hL
  have hcap := circle_cap q J L V j hq hL hV (le_congr (.eqRefl j) (by dsimp only [H]; ipra_ring) hj)
  have root := selected_root_radii (Γ := Γ) q J t c
  have count : Γ ⊢[PRAAx] le (length R) (num 11*β) :=
    count_of_center_with_reserve R (length R) _ _ M β root
      (remainder_factorization C R (length U) (length R) (evaluate (reference q J t c) qzero) qzero
        (outside_length q J t c) (GaussianMonicResidualRadius.zero_bounded _ _ (le_refl _)) root
        (selected_factorization q J t c qzero hs))
      (reference_center_lower q J L j hq hL hj)
      (center_upper G _ M (remainder_length q J t c) hcap)
      (GaussianRootSchedule.binary_length_correct (Γ := Γ) (two*M)).andE₁
      (le_trans (by ipra_le!) hβ)
  exact original_polynomial_margin (reference q J t c) C R (length U) (length R) w β g
    (outside_length q J t c) hb root guard count
    (actual_margin_at_reserve q J L j w hq hβ hL hw hb hj hcap) (selected_factorization q J t c w hs)

/-- **The counted margin of the returned split at a chart point**, at the stage of the length term
`L` and with the separation exponent `g`: `|P(w)| ≥ 1/2^(β(13 + 11(g+1)))`. -/
theorem counted_chart_lower (q y L j w g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le (num 100) y) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (num 4) (num 5)) :
    let J := reportJT q y
    let H := J+num 8
    let V := denominatorT q L H (resolutionT q L H)
    let t := reportSplitStage q J L
    let c := vertexCenter J V H j
    let R := selectedRoots q J t c
    (Γ ⊢[PRAAx] le j (two*H*V)) →
    (Γ ⊢[PRAAx] rootGuard R (length R) w (unit g)) →
    (Γ ⊢[PRAAx] lower (evaluate (reference q J t c) w) one
      (unit (majorantBits q J*(num 13+num 11*succ g)))) :=
  counted_chart_lower_at_reserve q (reportJT q y) L j w g hq (reserve_at_report q y hq hy) hL hw hb

/-- The counted table margin at any chart with at least 89 majorant bits. -/
theorem counted_table_lower_at_reserve (q J L j w g x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hβ : Γ ⊢[PRAAx] le (num 89) (majorantBits q J)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (num 4) (num 5)) :
    let H := J+num 8
    let V := denominatorT q L H (resolutionT q L H)
    let t := reportSplitStage q J L
    let c := vertexCenter J V H j
    let R := selectedRoots q J t c
    let E := majorantBits q J*(num 13+num 11*succ g)
    (Γ ⊢[PRAAx] le j (two*H*V)) →
    (Γ ⊢[PRAAx] rootGuard R (length R) w (unit g)) →
    (Γ ⊢[PRAAx] le (x+unit E) (unit (two*succ t))) →
    (Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ t)) (chartPoint c w)) x
      (unit E*unit (two*succ t))) := by
  intro H V t c R E hj guard hx
  let z := chartPoint c w
  have hE : Γ ⊢[PRAAx] le one (unit E) := unit_positive E
  have hW : Γ ⊢[PRAAx] le one (unit (two*succ t)) := unit_positive _
  have hD : Γ ⊢[PRAAx] le one (unit E*unit (two*succ t)) := Common.one_le_mul _ _ hE hW
  have hV : Γ ⊢[PRAAx] le one V := denominator_positive q L H (resolutionT q L H) hq
    (le_trans (Common.one_le_succ (num 7)) hL) (unit_positive _)
  have hs := report_split_success q J L hq hL
  have atSplit : Γ ⊢[PRAAx] lower (evaluate (CountedDiskPrincipalSplitChart.splitBuffer q J t) z)
      (x+unit E) (unit E*unit (two*succ t)) :=
    lower_mono _ one (unit E) (x+unit E) (unit E*unit (two*succ t)) hE hD
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (unit E) hx))
      (lower_congr (reference_value q J t c w hs) (.eqRefl _) (.eqRefl _)
        (counted_chart_lower_at_reserve q J L j w g hq hβ hL hw hb hj guard))
  exact lower_after_error _ _ x (unit E) (unit E*unit (two*succ t)) hE hD atSplit
    (distance_radius_mono _ _ one (unit (two*succ t)) (unit E) (unit E*unit (two*succ t)) hW hD
      (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))
      (distance_symmetric _ _ _ _ hW (PrincipalTaylorSplitValueError.scheduled_inner_error q J t z hs
        (chart_query_anchor J V H j w hV (le_refl _) (le_congr (.eqRefl j) (by ipra_ring) hj)
          (bounded_radius_mono w _ _ _ _ (Common.one_le_succ (num 4)) (le_refl one) (by ipra_le 1) hb)))))

/-- **The counted margin of the table at the point of the chart.** With `E = β(13 + 11(g+1))`,
`z = chartPoint c w`: `|source q J (t+1) (z)| ≥ x/(2^E·2^(2(t+1)))` if `x + 2^E ≤ 2^(2(t+1))`. -/
theorem counted_table_lower (q y L j w g x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le (num 100) y) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (num 4) (num 5)) :
    let J := reportJT q y
    let H := J+num 8
    let V := denominatorT q L H (resolutionT q L H)
    let t := reportSplitStage q J L
    let c := vertexCenter J V H j
    let R := selectedRoots q J t c
    let E := majorantBits q J*(num 13+num 11*succ g)
    (Γ ⊢[PRAAx] le j (two*H*V)) →
    (Γ ⊢[PRAAx] rootGuard R (length R) w (unit g)) →
    (Γ ⊢[PRAAx] le (x+unit E) (unit (two*succ t))) →
    (Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ t)) (chartPoint c w)) x
      (unit E*unit (two*succ t))) :=
  counted_table_lower_at_reserve q (reportJT q y) L j w g x hq (reserve_at_report q y hq hy) hL hw hb

#print axioms counted_chart_lower_at_reserve
#print axioms counted_chart_lower
#print axioms counted_table_lower_at_reserve
#print axioms counted_table_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCounted
