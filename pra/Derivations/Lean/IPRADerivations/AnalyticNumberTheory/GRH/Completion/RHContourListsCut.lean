import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsMarks

/-!
# The marked cut rectangle: no root of two lists on a side, the root of the context inside

The cut rectangle of `RHContourCut` is `[1/2 + 1/(16 T), 2] × [−U/S, U/S]`, written with the mesh
denominator `S₀ = cutS = 16 T · S`, the left numerator `L₀ = cutL = (8 T + 1) · S` and the height
numerator `U₀ = cutU = 16 T · U` (`T = reportLT n₀`; `S`, `U` the marks of the report rectangle).
The root of the exclusion context `rootContext Γ n₀ y q` is strictly inside it, but an entry of a
root list may lie on its left side `Re s = 1/2 + 1/(16 T)` or on its horizontal sides.

Two lists `Ru`, `Rt` (terms over the variables of the context and the root index) are given;
`R = append Ru Rt`, `M = length R`, `m = M + 2`. The marked cut rectangle is the marked rectangle
of `RHContourListsMarks` around the cut rectangle for the list `R`:

  `S' = markedS = S₀ · m`,
  `L' = markedL ∈ {L₀ m − (M + 1), …, L₀ m − 1}`,     `U' = markedU ∈ {U₀ m, …, U₀ m + M}`.

The mesh of the cut rectangle is refined by the factor `m`: on the mesh `S₀` itself the next
candidate to the left of the cut is at distance `1/S₀`, and `M + 1` of them need not stay to the
right of `1/2`. On the refined mesh the left side is at

  `1/2 + 1/(16 T) − i/(16 T · S · (M + 2))`,   `1 ≤ i ≤ M + 1`,

which is greater than `1/2 + 1/(16 T) − 1/(16 T · S) ≥ 1/2` and less than `1/2 + 1/(16 T)`.

* `marked_cut_rectangle`: in `rootContext Γ n₀ y q` (`100 ≤ n₀`, `1 ≤ q` in `Γ`): `1 ≤ S'`,
  `L' ≤ 2 S'`, `U' ≤ S' · (J + 2)`, the root of the context is strictly inside
  `[L'/S', 2] × [−U'/S', U'/S']`, and `offSides J S' L' U' Ru`, `offSides J S' L' U' Rt`.
* `marked_cut_left`: `S' < 2 L'` (the left side is strictly to the right of the critical line),
  `L' < L₀ m` (strictly to the left of the cut) and `L₀ m ≤ L' + (M + 1)`.
* `marked_cut_height`: `U₀ m ≤ U' ≤ U₀ m + M`.

Hypotheses of `marked_cut_rectangle` (explicit arguments, not proved here):

* `rightU : offRight J Ru`, `rightT : offRight J Rt`: no entry of the two lists has real part
  exactly `2` (the fixed right side of the rectangle family).

`marked_cut_left` has no hypothesis besides `100 ≤ n₀` and `1 ≤ q`; `marked_cut_height` has none and
holds in every context.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListsCut

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open OneSidedReportScaleTerms (reportLT)
open RetainedInteriorRootSquare (strictInterior)
open ContourCountRoots (offSides)
open SideMarksOffSides (offRight)
open RHRootGuardExclusion (rootContext)
open RHContourExclusion (anchorJ meshS theRoot rect_in_context)
open RHContourCut (cutS cutL cutU cut_rectangle)
open RHContourListsAppend (off_right_append off_sides_of_append)
open RHContourListsMarks (fine markS markL markU marked_rectangle marked_off_sides
  mark_left_right_of_half mark_left_lt mark_left_ge mark_height_range cut_half)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The mesh denominator of the marked cut rectangle for the two lists `Ru`, `Rt`. -/
abbrev markedS (n₀ y q : PTm n) (Ru Rt : PTm (n+1)) : PTm (n+1) :=
  markS (cutS n₀ y q) (append Ru Rt)

/-- The left numerator of the marked cut rectangle. -/
abbrev markedL (n₀ y q : PTm n) (Ru Rt : PTm (n+1)) : PTm (n+1) :=
  markL (anchorJ y q) (cutS n₀ y q) (cutL n₀ y q) (append Ru Rt)

/-- The height numerator of the marked cut rectangle. -/
abbrev markedU (n₀ y q : PTm n) (Ru Rt : PTm (n+1)) : PTm (n+1) :=
  markU (cutS n₀ y q) (cutU n₀ y q) (append Ru Rt)

/-- The left numerator of the cut rectangle is positive. -/
theorem cut_left_positive (n₀ y q : PTm n) (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hq : Γ ⊢[PRAAx] le one q) : rootContext Γ n₀ y q ⊢[PRAAx] le one (cutL n₀ y q) :=
  Common.one_le_mul _ _ (le_add_left one (num 8*Syn.shift (reportLT n₀)))
    (rect_in_context n₀ y q hn₀ hq).andE₁

/-- **The marked cut rectangle.** Its geometry, the root of the context strictly inside, and no
entry of the two lists on a side. -/
theorem marked_cut_rectangle (n₀ y q : PTm n) (Ru Rt : PTm (n+1))
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (rightU : rootContext Γ n₀ y q ⊢[PRAAx] offRight (anchorJ y q) Ru)
    (rightT : rootContext Γ n₀ y q ⊢[PRAAx] offRight (anchorJ y q) Rt) :
    rootContext Γ n₀ y q ⊢[PRAAx] le one (markedS n₀ y q Ru Rt) ⋏
      (le (markedL n₀ y q Ru Rt) (two*markedS n₀ y q Ru Rt) ⋏
        (le (markedU n₀ y q Ru Rt) (markedS n₀ y q Ru Rt*succ (succ (anchorJ y q))) ⋏
          (strictInterior (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
              (markedU n₀ y q Ru Rt) (theRoot n₀ y q) ⋏
            (offSides (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
                (markedU n₀ y q Ru Rt) Ru ⋏
              offSides (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
                (markedU n₀ y q Ru Rt) Rt)))) := by
  have c := cut_rectangle (Γ := Γ) n₀ y q hn₀ hq
  have m := marked_rectangle (anchorJ y q) (cutS n₀ y q) (cutL n₀ y q) (cutU n₀ y q)
    (succ (anchorJ y q)) (theRoot n₀ y q) (append Ru Rt) c.andE₁ (cut_left_positive n₀ y q hn₀ hq)
    c.andE₂.andE₁ c.andE₂.andE₂
  have off := off_sides_of_append (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
    (markedU n₀ y q Ru Rt) Ru Rt
    (marked_off_sides (anchorJ y q) (cutS n₀ y q) (cutL n₀ y q) (cutU n₀ y q) (append Ru Rt)
      (off_right_append (anchorJ y q) Ru Rt rightU rightT))
  exact .andI m.andE₁ (.andI m.andE₂.andE₁ (.andI m.andE₂.andE₂.andE₁
    (.andI m.andE₂.andE₂.andE₂ off)))

/-- **The marked left side lies strictly between the critical line and the cut**, within
`length (append Ru Rt) + 1` candidate steps of the cut. -/
theorem marked_cut_left (n₀ y q : PTm n) (Ru Rt : PTm (n+1))
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] lt (markedS n₀ y q Ru Rt) (two*markedL n₀ y q Ru Rt) ⋏
      (lt (markedL n₀ y q Ru Rt) (cutL n₀ y q*fine (append Ru Rt)) ⋏
        le (cutL n₀ y q*fine (append Ru Rt))
          (markedL n₀ y q Ru Rt+succ (length (append Ru Rt)))) := by
  have hL := cut_left_positive (Γ := Γ) n₀ y q hn₀ hq
  exact .andI
    (mark_left_right_of_half (anchorJ y q) (cutS n₀ y q) (cutL n₀ y q) (meshS n₀ y q)
      (append Ru Rt) hL (rect_in_context n₀ y q hn₀ hq).andE₁
      (cut_half (meshS n₀ y q) (Syn.shift (reportLT n₀))))
    (.andI (mark_left_lt (anchorJ y q) (cutS n₀ y q) (cutL n₀ y q) (append Ru Rt) hL)
      (mark_left_ge (anchorJ y q) (cutS n₀ y q) (cutL n₀ y q) (append Ru Rt) hL))

/-- The marked half-height is at least the one of the cut rectangle and at most
`length (append Ru Rt)` candidate steps above it. -/
theorem marked_cut_height (n₀ y q : PTm n) (Ru Rt : PTm (n+1)) (Δ : List (Fm PTm (n+1))) :
    Δ ⊢[PRAAx] le (cutU n₀ y q*fine (append Ru Rt)) (markedU n₀ y q Ru Rt) ⋏
      le (markedU n₀ y q Ru Rt) (cutU n₀ y q*fine (append Ru Rt)+length (append Ru Rt)) :=
  mark_height_range (cutS n₀ y q) (cutU n₀ y q) (append Ru Rt)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListsCut
