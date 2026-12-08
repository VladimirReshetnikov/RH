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
  have poly : Γ ⊢[PRAAx] le (num 3+q*(num 196*H+num 1104)) (num 255*(succ q*((H+num 8)*(H+num 8)))) := by
    ipra_le 255*𝔞 q*𝔞 H*𝔞 H + 3884*𝔞 q*𝔞 H + 15216*𝔞 q + 255*𝔞 H*𝔞 H + 4080*𝔞 H + 16317
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (congrMul (.eqRefl _) (Common.pw_two _).eqSymm)) poly

private theorem shift_count (q : PTm n) : Syn.shift (count q) = count (Syn.shift q) := by
  simp only [Syn.shift, GeneratedExponentTables.subst_count]

private theorem shift_height (J : PTm n) : Syn.shift (J+num 8) = Syn.shift J+num 8 := by
  simp only [Syn.shift, PTm.subst_add, PTm.subst_num]

private theorem shift_rowBound (H S : PTm n) :
    Syn.shift (two*(H*S)) = two*(Syn.shift H*Syn.shift S) := by
  simp only [Syn.shift, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, two, one]

private theorem shift_budget (q H : PTm n) :
    Syn.shift (vertexBudget q H) = vertexBudget (Syn.shift q) (Syn.shift H) := by
  simp only [Syn.shift, subst_vertexBudget]

private theorem shift_splitSource (q b J t : PTm n) :
    Syn.shift (splitSource q b J t) =
      splitSource (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) := by
  simp only [Syn.shift, subst_splitSource]

private theorem shift_vertexCenter (J S H j : PTm n) :
    Syn.shift (vertexCenter J S H j) =
      vertexCenter (Syn.shift J) (Syn.shift S) (Syn.shift H) (Syn.shift j) := by
  simp only [Syn.shift, subst_vertexCenter]

private theorem shift_num_le (c : ℕ) (a : PTm n)
    (h : Γ ⊢[PRAAx] le (num c) a) : Γ.map Fm.shift ⊢[PRAAx] le (num c) (Syn.shift a) := by
  simpa only [Syn.shift, PTm.subst_num] using Order.shift_le h

/-- **Circle cap of the scheduled retained table on a vertex chart.** -/
theorem source_circle_cap (q b J t S H j M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) (ht : Γ ⊢[PRAAx] le (num 550) t)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hM : Γ ⊢[PRAAx] le (vertexBudget q H) M) :
    Γ ⊢[PRAAx] sourceCircleCap q b J t (vertexCenter J S H j) M := by
  refine .allI (.impI ?_)
  let w : PTm (n+1) := var 0
  let U : Fm PTm (n+1) := canonical w ⋏ qnormSq w ≐ fraction one one
  let Δ := U :: Γ.map Fm.shift
  have hu : Δ ⊢[PRAAx] U := Prf.hyp0
  have q' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have b' : Δ ⊢[PRAAx] lt (Syn.shift b) (count (Syn.shift q)) := shift_count q ▸ (Order.shift_lt hb).wk
  have t' : Δ ⊢[PRAAx] le (num 550) (Syn.shift t) := (shift_num_le 550 t ht).wk
  have S' : Δ ⊢[PRAAx] le one (Syn.shift S) := (Order.shift_one_le hS).wk
  have H' : Δ ⊢[PRAAx] le (Syn.shift H) (Syn.shift J+num 8) := shift_height J ▸ (Order.shift_le hH).wk
  have j' : Δ ⊢[PRAAx] le (Syn.shift j) (two*(Syn.shift H*Syn.shift S)) :=
    shift_rowBound H S ▸ (Order.shift_le hj).wk
  have M' : Δ ⊢[PRAAx] le (vertexBudget (Syn.shift q) (Syn.shift H)) (Syn.shift M) :=
    shift_budget q H ▸ (Order.shift_le hM).wk
  have point := vertex_scorer_cap_at (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift S) (Syn.shift H)
    (Syn.shift j) (Syn.shift t) w q' b' t' S' H' j' (unit_bounded w hu.andE₂)
  have final : Δ ⊢[PRAAx] bounded (evaluate (splitSource (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t))
      (chartPoint (vertexCenter (Syn.shift J) (Syn.shift S) (Syn.shift H) (Syn.shift j)) w)) (Syn.shift M) one :=
    bounded_radius_mono_one M' point
  show Δ ⊢[PRAAx] bounded (evaluate (Syn.shift (splitSource q b J t))
    (chartPoint (Syn.shift (vertexCenter J S H j)) w)) (Syn.shift M) one
  rw [shift_splitSource, shift_vertexCenter]
  exact final

/-- **The retained circle cap on the scheduled table.** In the context of every retained slot the
scheduled Taylor table of the retained packet is bounded by `255 (q+1) (J+16)²` on the circle of
radius `15/8` about the point of real part two on the ordinate of the vertex. -/
theorem source_cap {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    RetainedSourceCircleCap Γ N y q := by
  obtain ⟨hq₃, -, hb₃, hL₃, hS₃, -, -, hj₃⟩ := slot_facts N y q hq hN hy
  let Δ := slotContext Γ N y q
  have hβ := CountedDiskPrincipalRootCount.report_majorant_bits (Γ := Δ) (lift q) (lift y)
  have ht : Δ ⊢[PRAAx] le (num 550)
      (reportSplitStage (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N))) :=
    RetainedCountedMarginStored.stage_large (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N))
      (le_trans (Common.one_le_succ (num 7)) hL₃) hβ
  exact source_circle_cap (lift q) (var 0) (reportJT (lift q) (lift y))
    (reportSplitStage (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N)))
    (scaleS (lift q) (lift y) (lift N)) (scaleH (lift q) (lift y)) row
    (num 255*(succ (lift q)*pw (scaleH (lift q) (lift y)+num 8) two))
    hq₃ hb₃ ht hS₃ (le_refl _) (le_congr (.eqRefl _) (by ipra_ring) hj₃) (budget_le_majorant _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVertexCapCircle
