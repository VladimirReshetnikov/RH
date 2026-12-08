import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedVertexCapCircle

/-!
# The retained per-slot contract from the root guard alone

`RetainedCountedMarginGoal` derives the retained pointwise contract
`CompletionPointwise.RetainedSlotGoal Γ N y q` (the stored squared norm of every retained
nonprincipal slot is at least `1/D²` at every unresolved vertex) from two hypotheses about the
counted reference of the retained packet: the root guard `RetainedRootGuard` and the circle cap
`RetainedSourceCircleCap`. `RetainedVertexCapCircle.source_cap` proves the circle cap. This module
removes it from the statements.

With `P` the counted reference of the `b`-th retained packet at a vertex, `R` its roots of chart
radius at most `14/15`, `G` its Blaschke remainder against `R`, `w` the chart coordinate of the
vertex, `β = majorantBits q J`, and `Γ` any context deriving `q ≥ 1`, `N ≥ 100`, `y ≥ 100`:

* `circle_cap`: `RetainedCircleCap Γ N y q`, that is `|G| ≤ 256 (q+1) (J+16)²` on the unit circle
  of the chart;
* `root_count`: `RetainedRootCount Γ N y q`, that is `#R ≤ 11 β`;
* `remainder_lower`: `RetainedRemainderLower Γ N y q`, that is `|G(w)| ≥ 2^{-13β}`;
* `slot_goal_of_guard`, `vertex_goal_of_guard`: the per-slot and per-vertex retained contracts from
  `RetainedRootGuard Γ N y q`;
* `retained_reports_of_guards`: the two retained contracts of the final assembly, at the cutoffs
  `N` and `2N` of the divisor context, from the two root guards;
* `grh_of_retained_guards`: the closed judgment `[] ⊢ RiemannIPRA.GRH` from the two principal node
  contracts and the two retained root guards.

Not proved here: `RetainedRootGuard` (no selected root of the counted reference within
`2^{-(γ-1)}` of the chart coordinate of the vertex, `γ = binaryLength (128 · reportLT N)`) is a
hypothesis of the last four statements, at the cutoffs `N` and `2N`; and the principal node
contracts `CompletionPointwise.PrincipalNodeGoal` at the same two cutoffs are hypotheses of
`grh_of_retained_guards`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVertexCapGoal

open_ipra
open LeanProofs.IPRA.Analysis
open CompletionInput (divisor divisorContext)
open CompletionPointwise (RetainedSlotGoal RetainedVertexGoal PrincipalNodeGoal vertices_of_slots
  grh_of_pointwise_slot_reports)
open OneSidedReportScaleTerms (reportLT)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open RetainedCountedMarginContext (scaleS column row lift slot_facts)
open RetainedCountedMarginGoal (RetainedRootGuard RetainedRootCount RetainedRemainderLower RetainedCircleCap
  RetainedSourceCircleCap circle_cap_of_source_cap slot_goal_of_source_cap)
open RetainedVertexCapCircle (source_cap)

variable {n : ℕ}

/-- **The retained circle cap.** The Blaschke remainder of the counted reference is bounded by the
report majorant on the unit circle of the vertex chart. -/
theorem circle_cap {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    RetainedCircleCap Γ N y q :=
  circle_cap_of_source_cap N y q hq hN hy (source_cap N y q hq hN hy)

/-- The root count and the remainder margin of the counted reference, together. -/
theorem counted {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    RetainedRootCount Γ N y q ∧ RetainedRemainderLower Γ N y q := by
  obtain ⟨hq₃, hy₃, hb₃, hL₃, hS₃, hl₃, hr₃, hj₃⟩ := slot_facts N y q hq hN hy
  have both := RetainedCountedMarginCap.counted_of_cap (lift q) (lift y) (reportLT (lift N))
    (scaleS (lift q) (lift y) (lift N)) column row (var 0) hq₃ hy₃ hb₃ hL₃ hS₃ hl₃ hr₃ hj₃
    (circle_cap N y q hq hN hy)
  exact ⟨both.1, both.2⟩

/-- **The retained root count.** At most `11 β` roots of the counted reference have chart radius at
most `14/15`. -/
theorem root_count {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    RetainedRootCount Γ N y q :=
  (counted N y q hq hN hy).1

/-- **The retained remainder margin.** The Blaschke remainder of the counted reference has modulus
at least `2^{-13β}` at the chart coordinate of the vertex. -/
theorem remainder_lower {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    RetainedRemainderLower Γ N y q :=
  (counted N y q hq hN hy).2

/-- **Retained slot contract from the root guard.** -/
theorem slot_goal_of_guard {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (guard : RetainedRootGuard Γ N y q) : RetainedSlotGoal Γ N y q :=
  slot_goal_of_source_cap N y q hq hN hy guard (source_cap N y q hq hN hy)

/-- **Retained vertex contract from the root guard.** -/
theorem vertex_goal_of_guard {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (guard : RetainedRootGuard Γ N y q) : RetainedVertexGoal Γ N y q :=
  vertices_of_slots N y q (slot_goal_of_guard N y q hq hN hy guard)

/-- The circle caps on the scheduled tables at the two cutoffs of the divisor context. -/
theorem source_caps_at_cutoffs :
    RetainedSourceCircleCap divisorContext reportCutoff reportCutoff divisor ∧
      RetainedSourceCircleCap divisorContext reportCutoff (two*reportCutoff) divisor := by
  have hq := CompletionInput.divisor_pos
  have hN := CompletionInput.cutoff_ge
  have h2N : divisorContext ⊢[PRAAx] le (num 100) (two*reportCutoff) :=
    le_trans hN (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right reportCutoff Common.one_le_two))
  exact ⟨source_cap _ _ _ hq hN hN, source_cap _ _ _ hq hN h2N⟩

/-- **The two retained contracts of the final assembly from the two root guards.** -/
theorem retained_reports_of_guards
    (guardN : RetainedRootGuard divisorContext reportCutoff reportCutoff divisor)
    (guard2N : RetainedRootGuard divisorContext reportCutoff (two*reportCutoff) divisor) :
    RetainedSlotGoal divisorContext reportCutoff reportCutoff divisor ∧
      RetainedSlotGoal divisorContext reportCutoff (two*reportCutoff) divisor := by
  have hq := CompletionInput.divisor_pos
  have hN := CompletionInput.cutoff_ge
  have h2N : divisorContext ⊢[PRAAx] le (num 100) (two*reportCutoff) :=
    le_trans hN (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right reportCutoff Common.one_le_two))
  exact ⟨slot_goal_of_guard _ _ _ hq hN hN guardN, slot_goal_of_guard _ _ _ hq hN h2N guard2N⟩

/-- **Conditional assembly.** The two principal node contracts and the retained root guards at the
two cutoffs give the closed object judgment. -/
theorem grh_of_retained_guards
    (pN : PrincipalNodeGoal divisorContext reportCutoff reportCutoff divisor)
    (p2N : PrincipalNodeGoal divisorContext reportCutoff (two*reportCutoff) divisor)
    (guardN : RetainedRootGuard divisorContext reportCutoff reportCutoff divisor)
    (guard2N : RetainedRootGuard divisorContext reportCutoff (two*reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  have r := retained_reports_of_guards guardN guard2N
  exact grh_of_pointwise_slot_reports pN p2N r.1 r.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVertexCapGoal
