import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedSourceClearanceGoal
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalClearanceGrid

/-!
# A Lipschitz bound for the stored retained Taylor table on a vertex chart

Fix a modulus `q ≥ 1`, a retained ordinal `b < count q`, an anchor `J` and a stage `t`. Let
`C = splitSource q b J t` be the scheduled Taylor table of the `b`-th retained packet at stage
`t + 1` and `T(z) = entry (values q J (t+1) z) (b+1)` the value the report stores at `z`; by
definition of the report `T(z)` is the Horner value of `C` at `z` (`values_succ`).

Write `K = t + 1`, `N = termCountFor q J K` (the length of `C`), `U = anchor J = 1024 (J+12)²` and
`A = magnitude q J = 2^11 (q+1) (U+1)²`. The constant

  `lip q J K = A · Σ_{i < N-1} (i+1) U^i`

(`CountedDiskPrincipalClearanceGrid.lip`, the constant already used for the principal table) is a
Lipschitz constant of Horner evaluation of any table of length `N` with coefficients of modulus at
most `A` on the disk `|z| ≤ U` (`GaussianRationalHornerLipschitz.evaluation_bound`).

Proved:

* `coefficient_bounds`: every coefficient of `C` has modulus at most `A`, for every stage. This is
  the retained counterpart of the private principal lemma of the clearance grid, from
  `RetainedTaylorSplitValueError.coefficient_bound`.
* `stored_lipschitz`: for `|x|, |y| ≤ U` and `|x − y| ≤ a/d` (`d ≥ 1`),
  `|T(x) − T(y)| ≤ lip q J K · a/d`.
* `chart_close`: on the chart `u ↦ c + (15/8) u`, `|u − r| ≤ 1/M` gives
  `|(c + (15/8) u) − (c + (15/8) r)| ≤ 2/M`.
* `chart_lipschitz`: on the chart of a vertex (`c = vertexCenter J S H j`, `S ≥ 1`, `H ≤ J + 8`,
  `j ≤ 2HS`), for `|u|, |r| ≤ 1` and `|u − r| ≤ 1/M` (`M ≥ 1`):

    `|T(c + (15/8) u) − T(c + (15/8) r)| ≤ 2 · lip q J K / M`.

  The chart points lie in the disk `|z| ≤ U` (`CountedDiskPrincipalBoundaryPhase.chart_query_anchor`).

The Lipschitz bound is derived from coefficient bounds of the table, not from the circle cap
`RetainedVertexCapCircle.source_cap` by a Cauchy estimate: the coefficient route needs no interior
estimate and reuses the generic Horner Lipschitz lemma exactly as the principal side does. The
price is the size of the constant (exponential in `N`), which only enlarges the finite mesh.

Nothing is assumed beyond the hypotheses listed in each signature; no open input in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMeshFloorLipschitz

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalBoundaryPhase (chart_query_anchor)
open CountedDiskPrincipalClearanceGrid (lip)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint circleRadius)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate)
open GaussianRationalHornerLipschitz (evaluation_bound)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GeneratedExponentTables (block count)
open GeneratedVertexNormSamples (values values_succ)
open NonprincipalExponentTaylorSplit (source)
open NonprincipalExponentTaylorTable (scheduled_length scheduled_lookup)
open QuadraticTaylorSplit (magnitude)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedCountedMarginReference (splitSource)
open RetainedTaylorSplitValueError (coefficient_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shift_count (q : PTm n) : Syn.shift (count q) = count (Syn.shift q) := by
  simp only [Syn.shift, GeneratedExponentTables.subst_count]

/-- **Coefficient cap of the retained table.** Every coefficient of the scheduled Taylor table of
the `b`-th retained packet, at any stage `k`, has modulus at most `magnitude q J`. -/
theorem coefficient_bounds (q b J k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    let A := entry (block q) b
    Γ ⊢[PRAAx] coefficientBounds (source (sndT A) q (fstT A) J k) (magnitude q J) := by
  intro A
  refine .allI (.impI ?_)
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let A' := entry (block (s q)) (s b)
  let C := source (sndT A') (s q) (fstT A') (s J) (s k)
  have eC : Syn.shift (source (sndT A) q (fstT A) J k) = C := by
    simp only [C, A', A, s, Syn.shift, NonprincipalExponentTaylorSplit.subst_source, subst_entry,
      GeneratedExponentTables.subst_block, subst_fstT, subst_sndT]
  have eM : Syn.shift (magnitude q J) = magnitude (s q) (s J) := by
    simp only [s, Syn.shift, QuadraticTaylorSplit.subst_magnitude]
  rw [eC, eM]
  let Δ := lt i (length C) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] s q ≐ succ (pred (s q)) := Common.pos_of_one_le (Order.shift_one_le hq).wk
  have hb' : Δ ⊢[PRAAx] lt (s b) (count (s q)) := shift_count q ▸ (Order.shift_lt hb).wk
  have hi : Δ ⊢[PRAAx] lt i (termCountFor (s q) (s J) (s k)) :=
    lt_congr (.eqRefl _) (scheduled_length _ _ _ _ _) Prf.hyp0
  have atIndex := scheduled_lookup (Γ := Δ) (sndT A') (s q) (fstT A') (s J) (s k) i hi
  exact bound_congr atIndex.eqSymm (.eqRefl _) (.eqRefl _)
    (coefficient_bound (s q) (s b) (s J) (coefficientPrecisionFor (s q) (s J) (s k))
      (monus (termCountFor (s q) (s J) (s k)) (succ i)) hq' hb')

/-- The value stored by the report is the Horner value of the scheduled table. -/
theorem stored_value (q b J t z : PTm n) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] evaluate (splitSource q b J t) z ≐ entry (values q J (succ t) z) (succ b) :=
  (values_succ q J (succ t) z b hb).eqSymm

/-- **Lipschitz bound of the stored retained table** on the disk `|z| ≤ anchor J`. -/
theorem stored_lipschitz (q b J t x y a d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hx : Γ ⊢[PRAAx] bounded x (anchor J) one) (hy : Γ ⊢[PRAAx] bounded y (anchor J) one)
    (hd : Γ ⊢[PRAAx] le one d) (hxy : Γ ⊢[PRAAx] distanceBounded x y a d) :
    Γ ⊢[PRAAx] distanceBounded (entry (values q J (succ t) x) (succ b))
      (entry (values q J (succ t) y) (succ b)) (lip q J (succ t)*a) d := by
  let A := entry (block q) b
  let C := source (sndT A) q (fstT A) J (succ t)
  have hlen : Γ ⊢[PRAAx] length C ≐ succ (pred (termCountFor q J (succ t))) :=
    (scheduled_length _ _ _ _ _).eqTrans (Common.pos_of_one_le (termCountFor_positive q J (succ t)))
  have h := evaluation_bound C x y _ _ _ a d hlen (coefficient_bounds q b J (succ t) hq hb) hx hy hd hxy
  exact distance_congr (stored_value q b J t x hb) (stored_value q b J t y hb) (.eqRefl _) (.eqRefl _) h

/-- The chart `u ↦ c + (15/8) u` at most doubles distances. -/
theorem chart_close (c u r M : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] distanceBounded u r one M) :
    Γ ⊢[PRAAx] distanceBounded (chartPoint c u) (chartPoint c r) two M := by
  have h8 := Common.one_le_succ (Γ := Γ) (num 7)
  have cap : Γ ⊢[PRAAx] bounded circleRadius two one :=
    bounded_radius_mono _ _ _ _ _ h8 (le_refl one) (by ipra_le 1) (radius_bounded (num 15) (num 8) h8)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (sum_distance c c _ _ zero _ M hM (distance_refl_zero c M hM) (distance_mul_left_one hM cap h))

/-- **Lipschitz bound on a vertex chart.** For `|u|, |r| ≤ 1` with `|u − r| ≤ 1/M`, the stored
values at the chart points differ by at most `2 · lip q J (t+1) / M`. -/
theorem chart_lipschitz (q b J t S H j u r M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Γ ⊢[PRAAx] bounded u one one) (hr : Γ ⊢[PRAAx] bounded r one one)
    (hM : Γ ⊢[PRAAx] le one M) (hur : Γ ⊢[PRAAx] distanceBounded u r one M) :
    Γ ⊢[PRAAx] distanceBounded
      (entry (values q J (succ t) (chartPoint (vertexCenter J S H j) u)) (succ b))
      (entry (values q J (succ t) (chartPoint (vertexCenter J S H j) r)) (succ b))
      (lip q J (succ t)*two) M := by
  let c := vertexCenter J S H j
  exact stored_lipschitz q b J t (chartPoint c u) (chartPoint c r) two M hq hb
    (chart_query_anchor J S H j u hS hH hj hu) (chart_query_anchor J S H j r hS hH hj hr) hM
    (chart_close c u r M hM hur)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMeshFloorLipschitz
