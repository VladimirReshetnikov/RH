import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedSourceClearanceGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedVertexCapGoal

/-!
# The retained root guard from a floor on the stored Taylor table

`RetainedCountedMarginGoal.RetainedRootGuard Γ N y q` is the one open input of the retained
pointwise contract (`RetainedVertexCapGoal.slot_goal_of_guard`). It is a statement about root
positions: in the context of a retained slot, no selected root of the counted reference `P` of
the `b`-th retained packet lies within `2^{-(γ-1)}` of the chart coordinate `w` of the vertex.

This module derives it from a lower bound on values. Notation, in the context of a retained slot
(an unresolved vertex `(i, j)` and a retained ordinal `b < count q`): `J = reportJT q y`,
`L = reportLT N`, `β = majorantBits q J`, `γ = binaryLength (128 L)`,
`D = 2^{β(13+11γ)+1}` the counted resolution, `k = β(13+11γ)+4` the stored stage (`2^k = 8D`),
`t = k − 1` the split stage, `c` the point of real part two on the ordinate of the vertex,
`T(z) = entry (values q J (t+1) z) (b+1)` the value the report stores for the `b`-th retained
character at `z` (the Horner value of its scheduled Taylor table; at `z` = the vertex it is the
quantity bounded below by `RetainedSlotGoal`), and `R` the selected roots of `P`.

* `RetainedSourceFloor Γ N y q` (the named hypothesis): in the slot context, for every `u`,

    `(u canonical and |w − u| ≤ 2^{-(γ-1)})  ⟶  |T(c + (15/8) u)| ≥ 2 · 2^{-(t+1)} = 1/(4D)`.

  It mentions neither the splitter nor a root: it is a floor on the stored table at the rational
  points of the disk of chart radius `2^{-(γ-1)}` about the vertex.
* `RetainedRootFloor Γ N y q`: the same implication for `u = R_m` only, for every `m < length R`.

Proved, for every context `Γ` deriving `q ≥ 1`, `N ≥ 100`, `y ≥ 100`:

* `root_floor_of_source_floor`: `RetainedSourceFloor → RetainedRootFloor` (no side condition);
* `root_guard_of_root_floor`, `root_guard_of_source_floor`: either floor gives `RetainedRootGuard`;
* `slot_goal_of_source_floor`, `vertex_goal_of_source_floor`: `RetainedSourceFloor` alone gives the
  retained per-slot and per-vertex contracts;
* `retained_reports_of_source_floors`: the two retained contracts of the final assembly from the
  floors at the cutoffs `N` and `2N` of the divisor context.

The identification `2 · 2^{-(t+1)} = 1/(4D)` at the stored stage is
`RetainedSourceClearancePoint.native_floor_of_stored`.

## The thresholds

The proof uses no bound on `P`: a selected root `ρ` is an exact zero of `P`, and `T` differs from
`P` by at most the split error `2^{-(t+1)} = 1/(8D)` at the chart point of `ρ`
(`RetainedTaylorSplitValueError.scheduled_error`), so `|T| ≤ 1/(8D)` there. Any floor above
`1/(8D)` at the points of the disk therefore excludes a selected root from the disk; `1/(4D)` is
used. The floor is needed at the root, a point of the disk that is not known in advance; this is
why the hypothesis is a floor on the disk and not at the vertex.

Required floor against delivered margin. `RetainedSourceFloor` asks for `|T| ≥ 1/(4D) =
2^{-(β(13+11γ)+3)}` on the disk; the contract it yields is `|T(vertex)| ≥ 1/D =
2^{-(β(13+11γ)+1)}` at the centre of the disk. At the centre the hypothesis reads `1/(4D)`, four
times less than the conclusion, so the hypothesis does not contain the conclusion and the
conclusion (one point) does not contain the hypothesis. But the two are floors of the same order
on the same stored program, and the passage through root positions (root count `≤ 11β`, remainder
floor `2^{-13β}`, Blaschke factorization) gains exactly that factor four at the centre. A floor
`1/D` at the vertex alone is already `RetainedSlotGoal`
(`RetainedCountedMarginStored.floor_of_lower`), with no guard. So: the root guard is derivable
from a value floor comparable to the final margin (smaller by the factor four), provided the
floor holds on the whole disk of chart radius `2^{-(γ-1)}`; as a reduction of strength the step
buys the factor four and nothing more.

A floor at the vertex only cannot replace it at a comparable threshold. The facts available about
`P` are the circle cap `|T| ≤ 255 (q+1) (J+16)²` (`RetainedVertexCapCircle.source_cap`), the
centre margin `|P(0)| ≥ 1/8` and the factorization. The polynomial `z − ρ` with
`|w − ρ| = 2^{-(γ-1)}` satisfies all three (`|w| ≥ 8/15`, so `|ρ| ≥ 1/8`) and has modulus
`2^{-(γ-1)}` at `w`; hence a floor at `w` that forces the guard from these facts must exceed
`2^{-(γ-1)}`. Conversely, by the maximum principle for the Blaschke remainder and
`|1 − ρ̄ w| ≥ 19/75` (`|ρ| ≤ 14/15`, `|w| ≤ 4/5`), a selected root within `2^{-(γ-1)}` of `w`
forces `|P(w)| < (75/19) · 256 (q+1) (J+16)² · 2^{-(γ-1)} < 2^{β+2-γ}`, so the floor
`2^{β+2-γ}` at the vertex suffices (this sufficiency is not formalized: the interior bound for the
remainder is not in the tree). Both `2^{-(γ-1)}` and `2^{β+2-γ}` exceed the delivered margin
`2^{-(β(13+11γ)+1)}` by a factor of at least `2^{β(13+11γ)-γ+2}`: a floor at the vertex strong
enough to give the guard is far stronger than the contract the guard is used to prove, and that
reduction would be circular in strength. It is not stated as a theorem here.

## Comparison with the principal side

`CountedDiskPrincipalSourceClearance.selected_entry_clear` is the same conversion at one root for
the principal character, with the floor `2 · 2^{-2(t+1)}`. The principal chain then replaces the
floor at the roots by a floor `3 · 2^{-2(t+1)}` at the nodes of a finite mesh, using a Lipschitz
constant of the scheduled table (`CountedDiskPrincipalClearanceGrid.guard_from_certificate`); that
mesh floor is the input `PrincipalSourceFloor.SourceNodeFloor`. No mesh form is derived here for
the retained table: `RetainedSourceFloor` quantifies over all canonical points of the disk.

Not proved here: `RetainedSourceFloor` (equivalently for the guard, `RetainedRootFloor`) is a
hypothesis, at each cutoff. It is the quantitative absence of zeros of the retained L-function
approximant near the vertex.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSourceClearanceGoal

open_ipra
open LeanProofs.IPRA.Analysis
open CompletionInput (divisor divisorContext)
open CompletionPointwise (RetainedSlotGoal RetainedVertexGoal vertices_of_slots)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open GaussianCoefficientNameBounds (unit)
open OneSidedReportScaleTerms (reportJT reportLT)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open RetainedCountedMarginContext (scaleH scaleS slotContext column row lift slot_facts)
open RetainedCountedMarginGoal (RetainedRootGuard)
open RetainedSourceClearanceGuard (diskFloor rootFloor root_floor_of_disk_floor separated_of_root_floor)
open RetainedVertexCapGoal (slot_goal_of_guard)

variable {n : ℕ}

/-- **Retained source floor (open).** In the context of a retained slot (an unresolved vertex
`(i, j)` of the report grid and a retained ordinal `b < count q`), let
`T(z) = entry (values q J (t+1) z) (b+1)` be the stored value of the scheduled Taylor table of the
`b`-th retained packet at stage `t + 1`, where `t + 1` is the stored stage (`2^{t+1} = 8D`), let
`c` be the point of real part two on the ordinate of the vertex and `w` the chart coordinate of the
vertex. The hypothesis is the derivation, in that context, of

  `∀ u, (u canonical and |w − u| ≤ 2^{-(γ-1)})  ⟶  |T(c + (15/8) u)| ≥ 2 · 2^{-(t+1)}`,

`γ = binaryLength (128 · reportLT N)`. In words: the stored approximant of the retained
L-function has modulus at least `1/(4D)` at every rational point of the disk of chart radius
`2^{-(γ-1)}` about the vertex. -/
def RetainedSourceFloor (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  let Q := lift q
  let J := reportJT Q (lift y)
  let L := reportLT (lift N)
  let H := J+num 8
  let S := scaleS Q (lift y) (lift N)
  slotContext Γ N y q ⊢[PRAAx] diskFloor Q (var 0) J (reportSplitStage Q J L) (vertexCenter J S H row)
    (vertexQuery S column) (unit (separationPrecision L))

/-- **Retained floor at the selected roots (open).** With `T`, `c`, `w` as in
`RetainedSourceFloor` and `R` the selected roots of the counted reference of the `b`-th retained
packet: the derivation, in the context of a retained slot, of

  `∀ m < length R, (R_m canonical and |w − R_m| ≤ 2^{-(γ-1)})  ⟶
     |T(c + (15/8) R_m)| ≥ 2 · 2^{-(t+1)}`.

It follows from `RetainedSourceFloor` (`root_floor_of_source_floor`). -/
def RetainedRootFloor (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  let Q := lift q
  let J := reportJT Q (lift y)
  let L := reportLT (lift N)
  let H := J+num 8
  let S := scaleS Q (lift y) (lift N)
  slotContext Γ N y q ⊢[PRAAx] rootFloor Q (var 0) J (reportSplitStage Q J L) (vertexCenter J S H row)
    (vertexQuery S column) (unit (separationPrecision L))

/-- The floor on the disk gives the floor at the selected roots. -/
theorem root_floor_of_source_floor {Γ : List (Fm PTm n)} (N y q : PTm n)
    (floor : RetainedSourceFloor Γ N y q) : RetainedRootFloor Γ N y q :=
  root_floor_of_disk_floor _ _ _ _ _ _ _ floor

/-- **The retained root guard from the floor at the selected roots.** -/
theorem root_guard_of_root_floor {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (floor : RetainedRootFloor Γ N y q) : RetainedRootGuard Γ N y q := by
  obtain ⟨hq₃, -, hb₃, hL₃, hS₃, -, -, hj₃⟩ := slot_facts N y q hq hN hy
  let Δ := slotContext Γ N y q
  have hβ := CountedDiskPrincipalRootCount.report_majorant_bits (Γ := Δ) (lift q) (lift y)
  have ht : Δ ⊢[PRAAx] le (num 550)
      (reportSplitStage (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N))) :=
    RetainedCountedMarginStored.stage_large (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N))
      (le_trans (Common.one_le_succ (num 7)) hL₃) hβ
  exact separated_of_root_floor (lift q) (var 0) (reportJT (lift q) (lift y))
    (reportSplitStage (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N)))
    (scaleS (lift q) (lift y) (lift N)) (scaleH (lift q) (lift y)) row
    (vertexQuery (scaleS (lift q) (lift y) (lift N)) column)
    (unit (separationPrecision (reportLT (lift N))))
    hq₃ hb₃ ht hS₃ (le_refl _) (le_congr (.eqRefl _) (by ipra_ring) hj₃) floor

/-- **The retained root guard from the source floor.** -/
theorem root_guard_of_source_floor {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (floor : RetainedSourceFloor Γ N y q) : RetainedRootGuard Γ N y q :=
  root_guard_of_root_floor N y q hq hN hy (root_floor_of_source_floor N y q floor)

/-- **Retained slot contract from the source floor.** -/
theorem slot_goal_of_source_floor {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (floor : RetainedSourceFloor Γ N y q) : RetainedSlotGoal Γ N y q :=
  slot_goal_of_guard N y q hq hN hy (root_guard_of_source_floor N y q hq hN hy floor)

/-- **Retained vertex contract from the source floor.** -/
theorem vertex_goal_of_source_floor {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (floor : RetainedSourceFloor Γ N y q) : RetainedVertexGoal Γ N y q :=
  vertices_of_slots N y q (slot_goal_of_source_floor N y q hq hN hy floor)

/-- The root guards at the two cutoffs of the divisor context from the two source floors. -/
theorem root_guards_of_source_floors
    (floorN : RetainedSourceFloor divisorContext reportCutoff reportCutoff divisor)
    (floor2N : RetainedSourceFloor divisorContext reportCutoff (two*reportCutoff) divisor) :
    RetainedRootGuard divisorContext reportCutoff reportCutoff divisor ∧
      RetainedRootGuard divisorContext reportCutoff (two*reportCutoff) divisor := by
  have hq := CompletionInput.divisor_pos
  have hN := CompletionInput.cutoff_ge
  have h2N : divisorContext ⊢[PRAAx] le (num 100) (two*reportCutoff) :=
    le_trans hN (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right reportCutoff Common.one_le_two))
  exact ⟨root_guard_of_source_floor _ _ _ hq hN hN floorN,
    root_guard_of_source_floor _ _ _ hq hN h2N floor2N⟩

/-- **The two retained contracts of the final assembly from the two source floors.** -/
theorem retained_reports_of_source_floors
    (floorN : RetainedSourceFloor divisorContext reportCutoff reportCutoff divisor)
    (floor2N : RetainedSourceFloor divisorContext reportCutoff (two*reportCutoff) divisor) :
    RetainedSlotGoal divisorContext reportCutoff reportCutoff divisor ∧
      RetainedSlotGoal divisorContext reportCutoff (two*reportCutoff) divisor := by
  have g := root_guards_of_source_floors floorN floor2N
  exact RetainedVertexCapGoal.retained_reports_of_guards g.1 g.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSourceClearanceGoal
