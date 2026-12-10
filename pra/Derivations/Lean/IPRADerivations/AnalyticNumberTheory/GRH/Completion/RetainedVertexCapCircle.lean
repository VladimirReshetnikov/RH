import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedVertexCapPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginGoal

/-!
# The circle cap of the scheduled retained Taylor table at a grid vertex

`RetainedCountedMarginGoal.RetainedSourceCircleCap Γ N y q` asks, in the context of a retained slot
(an unresolved vertex of the report grid and a retained ordinal `b < count q`), for the bound

  `|T(c + (15/8) u)| ≤ 255 (q+1) (J+16)²` for every canonical Gaussian rational `u` with `|u|² = 1`,

where `T` is the scheduled Taylor table of the `b`-th retained packet at the stage of the counted
reference and `c` is the point of real part two on the ordinate of the vertex. This module proves
it.

* `budget_le_majorant`: `3 + q (196 H + 1104) ≤ 255 (q+1) (H+8)²` for all terms `q`, `H` (the
  difference has nonnegative coefficients).
* `source_circle_cap`: the object statement `RetainedCountedMarginBoundary.sourceCircleCap` at the
  centre `vertexCenter J S H j`, for `q ≥ 1`, `b < count q`, a stage `t ≥ 550`, `S ≥ 1`,
  `H ≤ J + 8`, `j ≤ 2HS` and any bound `M ≥ 3 + q (196 H + 1104)`. It is the quantified form of
  `RetainedVertexCapPoint.vertex_scorer_cap_at`.
* `source_cap`: `RetainedSourceCircleCap Γ N y q` from `q ≥ 1`, `N ≥ 100`, `y ≥ 100` in `Γ`.

Of the slot context only the slot bound and the row bound are used; the stage bound `t ≥ 550` is
the existing `RetainedCountedMarginStored.stage_large`.

Not proved here: nothing is assumed beyond `q ≥ 1`, `N ≥ 100`, `y ≥ 100`. The whole circle is
covered: the distance of its points to the Taylor anchor is at most `anchor − 1/16`, inside the
inner disk of radius `anchor − 1/64`, hence their real part is at least `1/16`, inside the domain
`real part ≥ 1/32` of the raw cap.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVertexCapCircle

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalHorner (evaluate canonical)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalPowerAlgebra (unit_bounded)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportJT reportLT)
open RetainedCountedMarginBoundary (sourceCircleCap subst_splitSource subst_vertexCenter)
open RetainedCountedMarginContext (scaleH scaleS slotContext row lift slot_facts)
open RetainedCountedMarginGoal (RetainedSourceCircleCap)
open RetainedCountedMarginReference (splitSource)
open RetainedVertexCapPoint (vertexBudget subst_vertexBudget vertex_scorer_cap_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bound of the scheduled table is below the report majorant less one unit in 256. -/
theorem budget_le_majorant (q H : PTm n) :
    Γ ⊢[PRAAx] le (vertexBudget q H) (num 255*(succ q*pw (H+num 8) two)) := by
  have hsq := natEq (Common.pw_two (Γ := Γ) (H+num 8))
  unfold vertexBudget
  ipra_le 255*𝔞 q*𝔞 H*𝔞 H + 3884*𝔞 q*𝔞 H + 15216*𝔞 q + 255*𝔞 H*𝔞 H + 4080*𝔞 H + 16317
    with 255*(𝔞 q + 1)*hsq

/-- **Circle cap of the scheduled retained table on a vertex chart.** -/
theorem source_circle_cap (q b J t S H j M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) (ht : Γ ⊢[PRAAx] le (num 550) t)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hM : Γ ⊢[PRAAx] le (vertexBudget q H) M) :
    Γ ⊢[PRAAx] sourceCircleCap q b J t (vertexCenter J S H j) M := by
  unfold sourceCircleCap
  ipra_enter [hu] with [hq, hb, ht, hS, hH, hj, hM]
  exact bounded_radius_mono_one hM
    (vertex_scorer_cap_at _ _ _ _ _ _ _ (var 0) hq hb ht hS hH hj (unit_bounded (var 0) hu.andE₂))

/-- **The retained circle cap on the scheduled table.** In the context of every retained slot the
scheduled Taylor table of the retained packet is bounded by `255 (q+1) (J+16)²` on the circle of
radius `15/8` about the point of real part two on the ordinate of the vertex. -/
theorem source_cap {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    RetainedSourceCircleCap Γ N y q := by
  obtain ⟨hq₃, -, hb₃, hL₃, hS₃, -, -, hj₃⟩ := slot_facts N y q hq hN hy
  exact source_circle_cap (lift q) (var 0) (reportJT (lift q) (lift y))
    (reportSplitStage (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N)))
    (scaleS (lift q) (lift y) (lift N)) (scaleH (lift q) (lift y)) row
    (num 255*(succ (lift q)*pw (scaleH (lift q) (lift y)+num 8) two))
    hq₃ hb₃
    (RetainedCountedMarginStored.stage_large (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N))
      (le_trans (Common.one_le_succ (num 7)) hL₃)
      (CountedDiskPrincipalRootCount.report_majorant_bits (lift q) (lift y)))
    hS₃ (le_refl _) (by ipra_le sl hj₃) (budget_le_majorant _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVertexCapCircle
