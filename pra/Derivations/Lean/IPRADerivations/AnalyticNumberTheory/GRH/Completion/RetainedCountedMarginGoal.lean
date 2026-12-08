import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginContext
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginBoundary


/-!
# The retained per-slot contract from a root guard and a circle cap

`CompletionPointwise.RetainedSlotGoal Γ N y q` asks, in the context of an unresolved vertex
`(i, j)` of the report grid and a retained ordinal `b < count q`, for the floor `1/D² ≤ V_b` on the
stored squared norm of the `b`-th retained character, where `D = 2^{β(13+11γ)+1}` is the counted
resolution (`β = majorantBits q J`, `γ = binaryLength (128 L)`, `J = reportJT q y`,
`L = reportLT N`).

This module derives that contract from named hypotheses about the counted reference polynomial
`P` of the `b`-th retained packet (`RetainedCountedMarginReference`): the returned split of its
scheduled Taylor table `T`, read on the chart `w ↦ c + (15/8) w` centred at the point `c` of real
part two on the ordinate of the vertex. `R` denotes the roots of `P` of chart radius at most
`14/15`, `G` the Blaschke remainder of `P` against `R`, and `w` the chart coordinate of the vertex.

* `slot_goal_of_counted`: from `RetainedRootGuard` (every root in `R` is at chart distance at
  least `2^{-(γ-1)}` from `w`), `RetainedRootCount` (`#R ≤ 11β`) and `RetainedRemainderLower`
  (`|G(w)| ≥ 2^{-13β}`).
* `slot_goal_of_cap`: from `RetainedRootGuard` and `RetainedCircleCap` (`|G| ≤ 256(q+1)(J+16)²`
  on the unit circle of the chart); the cap yields the count and the remainder margin.
* `slot_goal_of_source_cap`: from `RetainedRootGuard` and `RetainedSourceCircleCap`
  (`|T| ≤ 255(q+1)(J+16)²` on the circle of radius `15/8` about `c`); this is the shortest list.
* `vertex_goal_of_source_cap`, `retained_reports_of_source_cap`,
  `grh_of_retained_guards_and_caps`: the per-vertex contract, the two retained contracts of the
  final assembly, and the closed judgment from them and the two principal node contracts.

The side conditions are `q ≥ 1`, `N ≥ 100`, `y ≥ 100` in `Γ`; of the vertex context only the
active column bound, the frontier bound (which gives real part at most one) and the row bound
are used. The three outside-region guards are not used.

## Comparison with the principal chain

The principal chain is `CountedDiskPrincipalAcceptance.report_accepts_of_root_clearance`: it
combines `CountedDiskPrincipalActualRemainder.actual_raw_margin`, whose hypotheses are a root
guard `hsep` and a circle cap `hcap` for the principal remainder, with the producer
`CountedDiskPrincipalUniformBoundary.circle_cap` of that cap, and leaves one open input, the root
guard `leftRootClearance`.

The retained chain proved here has the same shape. Every link other than the guard and the cap has
a retained producer, used here: success of the splitter
(`RetainedHorizontalNonprincipalCenter.split_success`), the centre margin of the returned split on
the line of real part two (`RetainedTaylorRightStripSplitMargin.split_lower`), the evaluator gap
between the stored value and the returned split (`RetainedTaylorSplitValueError.scheduled_error`,
an error `1/(8D)` because the stored stage `k` satisfies `2^k = 8D`), the factorization into
selected roots times the outward polynomial, the count from the centre comparison
(`CountedDiskBlaschkeCount.count_of_center_with_reserve`), the remainder margin
(`CountedDiskPrincipalRemainderUpperTransfer.report_remainder_lower`) and the passage from a cap on
`T` to a cap on `G` (`RetainedCountedMarginBoundary`). The retained stored value is the exact
Horner value of the scheduled table, so, unlike the principal side, no comparison between a raw
scorer sample and the stored value is needed.

What the principal side has and the retained side lacks:

* a producer of the circle cap. `CountedDiskPrincipalUniformBoundary.circle_cap` bounds the
  principal scorer on the chart circle by the majorant. For a retained character the only bound on
  this circle is `CountedDiskRetainedTaylorChart.uniform_chart_cap`, with the constant
  `magnitude q J · outerNumerator J`, which exceeds `256(q+1)(J+16)²` and so does not pay `β`; the
  sharp caps of `RetainedNonprincipalCircleCap` (`200 q (j+8)²`) are proved only on the charts of
  radius `63/32` centred on the horizontal contour lines.
* any reduction of the root guard. On the principal side `leftRootClearance` is derived from a
  finite mesh certificate (`CountedDiskPrincipalGridCertificate.root_clearance_of_bit`), and that
  certificate is what the principal node contract `PrincipalNodeGoal` feeds; no module mentions a
  root guard for a retained character at a grid vertex.

`RetainedDiskCountCharge.disk_count_le_charge` is not a producer of the count `#R ≤ 11β`: it
converts a cleared radius-power comparison `45^C ≤ A · 44^C` into a bound by the harmonic charge of
the horizontal report. The count is obtained here from the circle cap instead.

Not proved here: `RetainedRootGuard` and `RetainedSourceCircleCap` are hypotheses (in the other two
forms: `RetainedRootGuard` with `RetainedCircleCap`, or `RetainedRootGuard` with
`RetainedRootCount` and `RetainedRemainderLower`). The circle cap, and with it the root count and
the remainder floor, are proved in `RetainedVertexCapCircle` and `RetainedVertexCapGoal`, which
import this module. The root guard has no producer.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginGoal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CompletionInput (divisor divisorContext)
open CompletionPointwise (RetainedSlotGoal RetainedVertexGoal retainedSlotFloor retainedVertexContext
  vertices_of_slots)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedGridResolutionTerm (majorantT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qsub)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (vertexSamples)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT denominator_positive
  denominator_le_of_active)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedBudget (majorantBits)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open RetainedCountedMarginReference (selectedRoots remainder selected_root_radii)
open RetainedCountedMarginBoundary (sourceCircleCap circle_cap_of_source)
open CompletionPointwise (PrincipalNodeGoal grh_of_pointwise_slot_reports)
open RetainedReportLeftFrontier (firstCovered)
open RightGridVertexMargin (liftGrid)
open RetainedCountedMarginContext (scaleH scaleS slotContext column row lift slot_facts slot_floor_eq)

variable {n : ℕ}

/-! ### The named hypotheses -/

/-- The separation part of `rootGuard`: every listed root is at distance at least `1/B` from `z`. -/
def separated (R N z B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    lower (qsub (Syn.shift z) (entry (Syn.shift R) (var 0))) one (Syn.shift B))

/-- Roots of radius at most `14/15` that are separated from `z` satisfy the root guard. -/
theorem guard_of_separated {Γ : List (Fm PTm n)} (R N z B : PTm n)
    (hroots : Γ ⊢[PRAAx] rootRadii R N) (hsep : Γ ⊢[PRAAx] separated R N z B) :
    Γ ⊢[PRAAx] rootGuard R N z B :=
  .allI (.impI (.andI (hroots.allOpen.wk.impE Prf.hyp0).andE₂ (hsep.allOpen.wk.impE Prf.hyp0)))

/-- **Retained root guard (open).** In the context of a retained slot (an unresolved vertex
`(i, j)` of the report grid and a retained ordinal `b < count q`), let `P` be the counted
reference of the `b`-th retained packet: the split, returned at stage `k - 1` (`2^k = 8D`), of the
scheduled Taylor table of that nonprincipal character, on the chart `w ↦ c + (15/8) w` centred at
the point `c` of real part two on the ordinate of the vertex. Let `R` be the list of its roots of
chart radius at most `14/15` and `w` the chart coordinate of the vertex. The hypothesis is the
derivation, in that context, of

  `∀ m < length R, |w − R_m| ≥ 2^{-(γ-1)}`,   `γ = binaryLength (128 · reportLT N)`.

In words: the computed approximant of the retained L-function has no selected root within the
prescribed distance of the vertex. It is the retained counterpart of the hypothesis `hsep` of
`CountedDiskPrincipalActualRemainder.actual_raw_margin`; no existing module produces it. -/
def RetainedRootGuard (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  let Q := lift q
  let J := reportJT Q (lift y)
  let L := reportLT (lift N)
  let H := J+num 8
  let S := scaleS Q (lift y) (lift N)
  let R := selectedRoots Q (var 0) J (reportSplitStage Q J L) (vertexCenter J S H row)
  slotContext Γ N y q ⊢[PRAAx] separated R (length R) (vertexQuery S column) (unit (separationPrecision L))

/-- **Retained root count (open in the three-hypothesis form).** With `R` as in
`RetainedRootGuard`: the derivation, in the context of a retained slot, of `length R ≤ 11 β`,
`β = majorantBits q J`. It follows from `RetainedCircleCap` (`slot_goal_of_cap`). -/
def RetainedRootCount (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  let Q := lift q
  let J := reportJT Q (lift y)
  let L := reportLT (lift N)
  let H := J+num 8
  let S := scaleS Q (lift y) (lift N)
  let R := selectedRoots Q (var 0) J (reportSplitStage Q J L) (vertexCenter J S H row)
  slotContext Γ N y q ⊢[PRAAx] le (length R) (num 11*majorantBits Q J)

/-- **Retained remainder margin (open in the three-hypothesis form).** With `P`, `R`, `w` as in
`RetainedRootGuard` and `G` the Blaschke remainder of `P` against `R` (so that
`P(z) = G(z) · ∏_{ρ ∈ R} (z − ρ)/(1 − ρ̄ z)`): the derivation, in the context of a retained slot,
of `|G(w)| ≥ 2^{-13β}`. It follows from `RetainedCircleCap` (`slot_goal_of_cap`). -/
def RetainedRemainderLower (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  let Q := lift q
  let J := reportJT Q (lift y)
  let L := reportLT (lift N)
  let H := J+num 8
  let S := scaleS Q (lift y) (lift N)
  let G := remainder Q (var 0) J (reportSplitStage Q J L) (vertexCenter J S H row)
  slotContext Γ N y q ⊢[PRAAx] lower (evaluate G (vertexQuery S column)) one (unit (num 13*majorantBits Q J))

/-- **Retained circle cap (open).** With `G` as in `RetainedRemainderLower`: the derivation, in
the context of a retained slot, of

  `|G(u)| ≤ majorantT q (J+8) = 256 (q+1) (J+16)²` for every canonical Gaussian rational `u`
  with `|u|² = 1`.

On the unit circle the Blaschke factors have modulus one, so this bounds the returned split of the
retained Taylor table by the report majorant on the circle of radius `15/8` about the point of
real part two on the ordinate of the vertex. It is the retained counterpart of the hypothesis
`hcap` of `CountedDiskPrincipalActualRemainder.actual_raw_margin`. The existing bound
`CountedDiskRetainedTaylorChart.uniform_chart_cap` has a larger constant and does not produce
it. -/
def RetainedCircleCap (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  let Q := lift q
  let J := reportJT Q (lift y)
  let L := reportLT (lift N)
  let H := J+num 8
  let S := scaleS Q (lift y) (lift N)
  let G := remainder Q (var 0) J (reportSplitStage Q J L) (vertexCenter J S H row)
  slotContext Γ N y q ⊢[PRAAx] unitCircleCap G (majorantT Q H)

/-- **Retained circle cap on the scheduled table (open).** In the context of a retained slot, let
`T` be the scheduled Taylor table of the `b`-th retained packet at stage `(k - 1) + 1`, where `k`
is the stored stage (`2^k = 8D`; the two stages are derivably equal, and the value of `T` at the
centred vertex is then the stored value of the report), and let `c` be the point of real part two
on the ordinate of the vertex. The hypothesis is the derivation, in that context, of

  `|T(c + (15/8) u)| ≤ 255 (q+1) (J+16)²` for every canonical Gaussian rational `u` with
  `|u|² = 1`.

In words: the computed approximant of the retained L-function is bounded by the report majorant
(less one unit in 256) on the circle of radius `15/8` about `2 + i·(ordinate of the vertex)`. It
implies `RetainedCircleCap` (`circle_cap_of_source_cap`). It is proved in
`RetainedVertexCapCircle.source_cap`, which imports this module; the bound
`CountedDiskRetainedTaylorChart.uniform_chart_cap` on the same circle has the larger constant
`magnitude q J · outerNumerator J` and does not suffice. -/
def RetainedSourceCircleCap (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  let Q := lift q
  let J := reportJT Q (lift y)
  let L := reportLT (lift N)
  let H := J+num 8
  let S := scaleS Q (lift y) (lift N)
  slotContext Γ N y q ⊢[PRAAx] sourceCircleCap Q (var 0) J (reportSplitStage Q J L)
    (vertexCenter J S H row) (num 255*(succ Q*pw (H+num 8) two))

/-! ### The contract -/

/-- **Retained slot contract from guard, count and remainder margin.** -/
theorem slot_goal_of_counted {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (guard : RetainedRootGuard Γ N y q) (rootCount : RetainedRootCount Γ N y q)
    (remainderLower : RetainedRemainderLower Γ N y q) :
    RetainedSlotGoal Γ N y q := by
  obtain ⟨hq₃, -, hb₃, hL₃, hS₃, hl₃, hr₃, hj₃⟩ := slot_facts N y q hq hN hy
  have hβ := CountedDiskPrincipalRootCount.report_majorant_bits (Γ := slotContext Γ N y q) (lift q) (lift y)
  have key := RetainedCountedMarginStored.slot_margin (lift q) (reportJT (lift q) (lift y))
    (reportLT (lift N)) (scaleS (lift q) (lift y) (lift N)) column row (var 0)
    hq₃ hb₃ hL₃ hβ hS₃ hl₃ hr₃ hj₃
    (guard_of_separated _ _ _ _ (selected_root_radii _ _ _ _ _) guard) rootCount remainderLower
  show slotContext Γ N y q ⊢[PRAAx] retainedSlotFloor N y q
  rw [slot_floor_eq]
  exact key

/-- **Retained slot contract from the root guard and the circle cap.** -/
theorem slot_goal_of_cap {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (guard : RetainedRootGuard Γ N y q) (cap : RetainedCircleCap Γ N y q) :
    RetainedSlotGoal Γ N y q := by
  obtain ⟨hq₃, hy₃, hb₃, hL₃, hS₃, hl₃, hr₃, hj₃⟩ := slot_facts N y q hq hN hy
  have both := RetainedCountedMarginCap.counted_of_cap (lift q) (lift y) (reportLT (lift N))
    (scaleS (lift q) (lift y) (lift N)) column row (var 0) hq₃ hy₃ hb₃ hL₃ hS₃ hl₃ hr₃ hj₃ cap
  exact slot_goal_of_counted N y q hq hN hy guard both.1 both.2

/-- The per-vertex contract from the root guard and the circle cap. -/
theorem vertex_goal_of_cap {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (guard : RetainedRootGuard Γ N y q) (cap : RetainedCircleCap Γ N y q) :
    RetainedVertexGoal Γ N y q :=
  vertices_of_slots N y q (slot_goal_of_cap N y q hq hN hy guard cap)

/-- **The two retained contracts of the final assembly.** At the cutoffs `N` and `2N` of the
divisor context, the root guards and circle caps give both retained inputs of
`CompletionPointwise.grh_of_pointwise_slot_reports`. -/
theorem retained_reports_of_cap
    (guardN : RetainedRootGuard divisorContext reportCutoff reportCutoff divisor)
    (capN : RetainedCircleCap divisorContext reportCutoff reportCutoff divisor)
    (guard2N : RetainedRootGuard divisorContext reportCutoff (two*reportCutoff) divisor)
    (cap2N : RetainedCircleCap divisorContext reportCutoff (two*reportCutoff) divisor) :
    RetainedSlotGoal divisorContext reportCutoff reportCutoff divisor ∧
      RetainedSlotGoal divisorContext reportCutoff (two*reportCutoff) divisor := by
  have hq := CompletionInput.divisor_pos
  have hN := CompletionInput.cutoff_ge
  have h2N : divisorContext ⊢[PRAAx] le (num 100) (two*reportCutoff) :=
    le_trans hN (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right reportCutoff Common.one_le_two))
  exact ⟨slot_goal_of_cap _ _ _ hq hN hN guardN capN, slot_goal_of_cap _ _ _ hq hN h2N guard2N cap2N⟩

/-- **The cap on the scheduled table gives the cap on the remainder.** -/
theorem circle_cap_of_source_cap {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (cap : RetainedSourceCircleCap Γ N y q) : RetainedCircleCap Γ N y q := by
  obtain ⟨hq₃, -, hb₃, hL₃, hS₃, -, -, hj₃⟩ := slot_facts N y q hq hN hy
  let Δ := slotContext Γ N y q
  have hβ := CountedDiskPrincipalRootCount.report_majorant_bits (Γ := Δ) (lift q) (lift y)
  have ht : Δ ⊢[PRAAx] le (num 550)
      (reportSplitStage (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N))) :=
    RetainedCountedMarginStored.stage_large (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N))
      (le_trans (Common.one_le_succ (num 7)) hL₃) hβ
  have hX : Δ ⊢[PRAAx] le one (succ (lift q)*pw (scaleH (lift q) (lift y)+num 8) two) :=
    Common.one_le_mul _ _ (Common.one_le_succ _)
      (pw_one_le (le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)) _)
  have hM : Δ ⊢[PRAAx] le (one+num 255*(succ (lift q)*pw (scaleH (lift q) (lift y)+num 8) two))
      (majorantT (lift q) (scaleH (lift q) (lift y))) :=
    le_congr (by ipra_ring) (by unfold majorantT; ipra_ring)
      (add_le_add_left (num 255*(succ (lift q)*pw (scaleH (lift q) (lift y)+num 8) two)) hX)
  exact circle_cap_of_source (lift q) (var 0) (reportJT (lift q) (lift y))
    (reportSplitStage (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N)))
    (scaleS (lift q) (lift y) (lift N)) (scaleH (lift q) (lift y)) row
    (majorantT (lift q) (scaleH (lift q) (lift y)))
    (num 255*(succ (lift q)*pw (scaleH (lift q) (lift y)+num 8) two))
    hq₃ hb₃ ht hS₃ (le_refl _) (le_congr (.eqRefl _) (by ipra_ring) hj₃) hM cap

/-- **Retained slot contract from the root guard and the cap on the scheduled table.** -/
theorem slot_goal_of_source_cap {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (guard : RetainedRootGuard Γ N y q) (cap : RetainedSourceCircleCap Γ N y q) :
    RetainedSlotGoal Γ N y q :=
  slot_goal_of_cap N y q hq hN hy guard (circle_cap_of_source_cap N y q hq hN hy cap)

/-- The per-vertex contract from the root guard and the cap on the scheduled table. -/
theorem vertex_goal_of_source_cap {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (guard : RetainedRootGuard Γ N y q) (cap : RetainedSourceCircleCap Γ N y q) :
    RetainedVertexGoal Γ N y q :=
  vertices_of_slots N y q (slot_goal_of_source_cap N y q hq hN hy guard cap)

/-- The two retained contracts of the final assembly from guards and caps on the scheduled
tables. -/
theorem retained_reports_of_source_cap
    (guardN : RetainedRootGuard divisorContext reportCutoff reportCutoff divisor)
    (capN : RetainedSourceCircleCap divisorContext reportCutoff reportCutoff divisor)
    (guard2N : RetainedRootGuard divisorContext reportCutoff (two*reportCutoff) divisor)
    (cap2N : RetainedSourceCircleCap divisorContext reportCutoff (two*reportCutoff) divisor) :
    RetainedSlotGoal divisorContext reportCutoff reportCutoff divisor ∧
      RetainedSlotGoal divisorContext reportCutoff (two*reportCutoff) divisor := by
  have hq := CompletionInput.divisor_pos
  have hN := CompletionInput.cutoff_ge
  have h2N : divisorContext ⊢[PRAAx] le (num 100) (two*reportCutoff) :=
    le_trans hN (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right reportCutoff Common.one_le_two))
  exact ⟨slot_goal_of_source_cap _ _ _ hq hN hN guardN capN,
    slot_goal_of_source_cap _ _ _ hq hN h2N guard2N cap2N⟩

/-- **Conditional assembly.** The two principal node contracts, and the retained root guards and
circle caps at the two cutoffs, give the closed object judgment. -/
theorem grh_of_retained_guards_and_caps
    (pN : PrincipalNodeGoal divisorContext reportCutoff reportCutoff divisor)
    (p2N : PrincipalNodeGoal divisorContext reportCutoff (two*reportCutoff) divisor)
    (guardN : RetainedRootGuard divisorContext reportCutoff reportCutoff divisor)
    (capN : RetainedSourceCircleCap divisorContext reportCutoff reportCutoff divisor)
    (guard2N : RetainedRootGuard divisorContext reportCutoff (two*reportCutoff) divisor)
    (cap2N : RetainedSourceCircleCap divisorContext reportCutoff (two*reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  have r := retained_reports_of_source_cap guardN capN guard2N cap2N
  exact grh_of_pointwise_slot_reports pN p2N r.1 r.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginGoal
