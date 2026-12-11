import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginStored
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginBoundary
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSourceClearance
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.LogicTactics

/-!
# Clearance of one selected root of a retained reference from a floor on the stored table

Fix a modulus `q ≥ 1`, a retained ordinal `b < count q`, an anchor `J`, a split stage `t ≥ 550`, a
grid denominator `S ≥ 1`, a height `H ≤ J + 8` and a row `j ≤ 2HS`. Let `c` be the point of real
part two on the ordinate `j/S`, `T` the scheduled Taylor table of the `b`-th retained packet at
stage `t + 1` (its value at `z` is `entry (values q J (t+1) z) (b+1)`, the value the report stores),
`P` the counted reference of `RetainedCountedMarginReference` (the returned split of `T` on the
chart `u ↦ c + (15/8) u`) and `R` the list of the roots of `P` of chart radius at most `14/15`.

This is the retained counterpart of `CountedDiskPrincipalSourceClearance`, at one point:

* `selected_reference_zero`: `P(R_k) = 0` for `k < length R`;
* `stored_reference_error`: `|T(c + (15/8) r) − P(r)| ≤ 2^{-(t+1)}` for `|r| ≤ 1` (the existing
  `RetainedTaylorSplitValueError.scheduled_error` read on the chart);
* `reference_nonzero_of_floor`: `|T(c + (15/8) r)| ≥ 2 · 2^{-(t+1)}` implies `P(r) ≠ 0`;
* `clear_at`: if the implication `floorAt`

    `(R_k canonical and |w − R_k| ≤ 1/B)  ⟶  |T(c + (15/8) R_k)| ≥ 2 · 2^{-(t+1)}`

  is derivable, then `|w − R_k| ≥ 1/B`. Here `w` and `B ≥ 1` are arbitrary;
* `native_floor_of_stored`: at the split stage `t = reportSplitStage q J L` of the report, where
  `2^{t+1} = 8D` for the counted resolution `D`, the floor `|V| ≥ 1/(4D)` on the value stored at
  the prescribed stage is the floor `|V| ≥ 2 · 2^{-(t+1)}` at stage `t + 1`.

The argument of `clear_at` uses no bound on `P` at all: a selected root is an exact zero of `P`,
`T` differs from `P` by at most `2^{-(t+1)}` at that point, so `T` is smaller than `2 · 2^{-(t+1)}`
there. The floor is therefore required at the root itself, not at `w`.

Not proved here: the floor is a hypothesis (`hfloor` of `clear_at`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSourceClearancePoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeFactorization (linearBody linear_at)
open CountedDiskPrincipalBoundaryGeometry (chart_query_in_source)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qzero canonical)
open GaussianRationalLowerBounds (lower lower_congr norm_positive)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub qnormSq squaredTolerance
  squared_tolerance_represents comparison_of_cleared)
open GaussianRationalProductAlgebra (product_zero_at)
open GaussianRationalRootLogDerivative (nonzero_of_norm_positive)
open GaussianRationalSyntheticDivision (qmul_zero_right)
open GaussianRationalValueEquality (difference_zero_of_equal_values value_equal_refl)
open GeneratedExponentTables (block count)
open GeneratedVertexNormSamples (values values_succ)
open NonprincipalExponentTaylorSplit (status)
open PrincipalTaylorActiveAgreement (sampling_denominator)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open RetainedCountedMarginReference (reference selectedRoots reference_value selected_factorization)
open RetainedCountedMarginStored (stage_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **A selected root is a zero of the reference.** -/
theorem selected_reference_zero (q b J t c k : PTm n)
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one)
    (hk : Γ ⊢[PRAAx] lt k (length (selectedRoots q b J t c))) :
    Γ ⊢[PRAAx] evaluate (reference q b J t c) (entry (selectedRoots q b J t c) k) ≐ qzero := by
  let R := selectedRoots q b J t c
  let x := entry R k
  have linearZero : Γ ⊢[PRAAx] inst2 linearBody k (pairT R x) ≐ qzero :=
    (linear_at R x k).eqTrans (difference_zero_of_equal_values x x (value_equal_refl x))
  ipra_rw [selected_factorization q b J t c x hs,
    product_zero_at linearBody (length R) k (pairT R x) hk linearZero]
  exact qmul_zero_right _

/-- **Evaluator gap on the chart.** The stored Taylor value of the packet at the chart point of
`r`, `|r| ≤ 1`, is within `2^{-(t+1)}` of the reference at `r`. -/
theorem stored_reference_error (q b J t S H j r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hr : Γ ⊢[PRAAx] bounded r one one) :
    Γ ⊢[PRAAx] distanceBounded
      (entry (values q J (succ t) (chartPoint (vertexCenter J S H j) r)) (succ b))
      (evaluate (reference q b J t (vertexCenter J S H j)) r) one (unit (succ t)) := by
  let c := vertexCenter J S H j
  exact distance_congr (values_succ q J (succ t) (chartPoint c r) b hb).eqSymm
    (reference_value q b J t c r hs).eqSymm (.eqRefl _) (.eqRefl _)
    (RetainedTaylorSplitValueError.scheduled_error q b J t _ (Common.pos_of_one_le hq) hb hs
      (chart_query_in_source J S H j r hS hH hj hr))

/-- **A floor above twice the evaluator error excludes a zero of the reference.** -/
theorem reference_nonzero_of_floor (q b J t S H j r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let A := entry (block q) b
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J t ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hr : Γ ⊢[PRAAx] bounded r one one)
    (hl : Γ ⊢[PRAAx] lower
      (entry (values q J (succ t) (chartPoint (vertexCenter J S H j) r)) (succ b)) two (unit (succ t))) :
    Γ ⊢[PRAAx] neg (evaluate (reference q b J t (vertexCenter J S H j)) r ≐ qzero) := by
  have hd : Γ ⊢[PRAAx] le one (unit (succ t)) := unit_positive _
  exact nonzero_of_norm_positive _ (norm_positive _ _ _ (le_refl one) hd
    (lower_after_error _ _ one one (unit (succ t)) (le_refl one) hd
      (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) hl)
      (stored_reference_error q b J t S H j r hq hb hs hS hH hj hr)))

/-- The floor of the stored table at the chart point of `u`, conditional on `u` being a canonical
Gaussian rational within `1/B` of `w`:

  `(u canonical and |w − u| ≤ 1/B)  ⟶  |T(c + (15/8) u)| ≥ 2 · 2^{-(t+1)}`,

where `T(z) = entry (values q J (t+1) z) (b+1)`. -/
def floorAt (q b J t c w B u : PTm n) : Fm PTm n :=
  (canonical u ⋏ distanceBounded w u one B) ⟶
    lower (entry (values q J (succ t) (chartPoint c u)) (succ b)) two (unit (succ t))

/-- **Clearance of one selected root.** If the stored table has modulus at least `2 · 2^{-(t+1)}`
at the chart point of the selected root `R_k` whenever that root is within `1/B` of `w`, then the
root is at distance at least `1/B` from `w`. -/
theorem clear_at (q b J t S H j w B k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) (ht : Γ ⊢[PRAAx] le (num 550) t)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hk : Γ ⊢[PRAAx] lt k (length (selectedRoots q b J t (vertexCenter J S H j))))
    (hroot : Γ ⊢[PRAAx] canonical (entry (selectedRoots q b J t (vertexCenter J S H j)) k) ⋏
      bounded (entry (selectedRoots q b J t (vertexCenter J S H j)) k) (num 14) (num 15))
    (hfloor : Γ ⊢[PRAAx] floorAt q b J t (vertexCenter J S H j) w B
      (entry (selectedRoots q b J t (vertexCenter J S H j)) k)) :
    Γ ⊢[PRAAx] lower (qsub w (entry (selectedRoots q b J t (vertexCenter J S H j)) k)) one B := by
  let c := vertexCenter J S H j
  let r := entry (selectedRoots q b J t c) k
  have hs := RetainedHorizontalNonprincipalCenter.split_success q b J t hq hb ht
  have hr1 : Γ ⊢[PRAAx] bounded r one one := by ipra_radius_mono hroot.andE₂
  ipra_rcases RationalArgmin.total (squaredTolerance one B) (qnormSq (qsub w r)) as hlo | hn
  · exact hlo
  · have pass := reference_nonzero_of_floor q b J t S H j r hq.wk hb.wk hs.wk hS.wk hH.wk hj.wk hr1.wk
      (hfloor.wk.impE (.andI hroot.andE₁.wk hn))
    exact .botE _ (pass.impE (selected_reference_zero q b J t c k hs.wk hk.wk))

/-- **The floor in the units of the report.** At the split stage of the report the stored stage is
`t + 1` and `2^{t+1} = 8D`, so a floor `1/(4D)` on the stored value is the floor
`2 · 2^{-(t+1)}` of `floorAt`. -/
theorem native_floor_of_stored (q J L z b : PTm n)
    (h : Γ ⊢[PRAAx] lower (entry (values q J (prescribedStage q J L) z) (succ b)) one
      (num 4*resolutionT q L (J+num 8))) :
    Γ ⊢[PRAAx] lower (entry (values q J (succ (reportSplitStage q J L)) z) (succ b)) two
      (unit (succ (reportSplitStage q J L))) := by
  let t := reportSplitStage q J L
  let k := prescribedStage q J L
  let D := resolutionT q L (J+num 8)
  have hStage : Γ ⊢[PRAAx] succ t ≐ k := stage_succ q J L
  have scale : Γ ⊢[PRAAx] unit (succ t) ≐ num 8*D := by
    ipra_rw [hStage] using [unit]
    exact sampling_denominator q J L
  have h4 : Γ ⊢[PRAAx] le one (num 4*D) := by ipra_metric_pos
  have h8 : Γ ⊢[PRAAx] le one (num 8*D) := by ipra_metric_pos
  have enough : Γ ⊢[PRAAx] le (two*(num 4*D)) (one*(num 8*D)) := by ipra_le!
  have cmp := comparison_of_cleared _ _ _ _ _ _ (by ipra_metric_pos) (by ipra_metric_pos)
    (squared_tolerance_represents two (num 8*D) h8) (squared_tolerance_represents one (num 4*D) h4)
    (le_congr (by ipra_ring) (by ipra_ring) (AnalyticNumberTheory.PhiLower.le_mul_mono enough enough))
  dsimp only [t, k, D] at hStage scale
  ipra_rw [scale, hStage]
  exact RationalArgmin.transitive cmp h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSourceClearancePoint
