import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootHeadWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinMass

/-!
# The grid guards of the head from the grid guards of the real continuation

`FootHeadStart.vertical_start_head` and `FootHeadMass.mass_side_at_foot_window` ask for
`ActualScheduleWindow.gridGuards G (32·tt(x)) (T(x)) x` with `G = nodeJoinStage g s₀ c T P`, the
kernel grid of the continuation: the guards at the LAST stage datum `(T(x), x)` for the argument
floor of the head. The real continuation carries `gridGuards G A' t' x` at its own stages `t' < T(x)`
and its own floors `A' = 32·tail(…)`. The guards are monotone in the floor, and on a stage family
(`ActualScheduleFamily.stageGrid`; `nodeJoinStage g s₀ c T P` is one, by definition) they do not
depend on the stage.

## Results

* `doublings_mono`: `doublings G A x ≤ doublings G A' x` for `A ≤ A'`;
* `grid_guards_mono`: `gridGuards G A' t x` gives `gridGuards G A t x` for `A ≤ A'`;
* `stage_guards_transfer`: `gridGuards (stageGrid g₀) A t' x` gives `gridGuards (stageGrid g₀) A t x`;
* `foot_head_guards`: **`gridGuards (nodeJoinStage g s₀ c T P) (32·tt(x)) (T(x)) x` from
  `gridGuards (nodeJoinStage g s₀ c T P) A' t' x` at any stage `t'` and any floor
  `A' ≥ 32·tt(x)`.**
* `foot_head_offset`: **the offset guard `o(t, x) ≤ b₀` of the kernel grid of the continuation**,
  at every stage, with no hypothesis (`NodeJoinGrid.node_anchor_room`,
  `AnchoredChainGrid.anchor_offset_room`).

Not proved here: the guards of the real continuation at some stage (a hypothesis of the real
continuation itself); `32·tt(x) ≤ A'`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadGuards

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen meshScale)
open AnchoredChainGrid (anchor_offset_room)
open NodeJoinGrid (node_anchor_room)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleWindow (doublings gridGuards)
open ActualScheduleFamily (stageGrid at_stage baseDoublings doublings_stage grid_guards_stage)
open AnchoredChainGrid (anchorGrid)
open NodeJoinGrid (nodeGrid nodeExp)
open NodeJoinMass (nodeJoinStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The number of doublings is nondecreasing in the argument floor. -/
theorem doublings_mono (G : Grid) (A A' x : PTm n) (h : Γ ⊢[PRAAx] le A A') :
    Γ ⊢[PRAAx] le (doublings G A x) (doublings G A' x) :=
  add_le_add_left two (Division.quo_mono (.eqRefl _) (mul_le_mul_right _ (mul_le_mul_left two h)))

/-- **The grid guards are monotone in the argument floor.** -/
theorem grid_guards_mono (G : Grid) (A A' t x : PTm n) (h : Γ ⊢[PRAAx] le A A')
    (guards : Γ ⊢[PRAAx] gridGuards G A' t x) : Γ ⊢[PRAAx] gridGuards G A t x :=
  .andI guards.andE₁
    (.andI guards.andE₂.andE₁
      (le_trans
        (mul_le_mul_left two
          (mul_le_mul_right _ (pw_le_pw_exp Common.one_le_two (doublings_mono G A A' x h))))
        guards.andE₂.andE₂))

/-- **On a stage family the grid guards do not depend on the stage.** -/
theorem stage_guards_transfer (g₀ : Grid) (A t t' x : PTm n)
    (guards : Γ ⊢[PRAAx] gridGuards (stageGrid g₀) A t' x) :
    Γ ⊢[PRAAx] gridGuards (stageGrid g₀) A t x :=
  let y := pairT t' x
  let hgrid : Γ ⊢[PRAAx] scalarAt (stageGrid g₀).gridClock y ≐ scalarAt g₀.gridClock x :=
    at_stage _ t' x
  grid_guards_stage g₀ A t x
    (le_congr (.eqRefl _) (at_stage g₀.shiftNumerator t' x) guards.andE₂.andE₁)
    (le_congr
      (congrMul (.eqRefl two)
        (congrMul (congrAp2 powF (doublings_stage g₀ A x).eqSymm (.eqRefl two))
          (congrMul (congrAp2 powF hgrid.eqSymm (.eqRefl two))
            (congrMul (.eqRefl (num 4)) (congrAp2 powF
              (congrMonus (at_stage g₀.logClock t' x).eqSymm hgrid.eqSymm) (.eqRefl two)))))).eqSymm
      (congrAp2 factF (at_stage g₀.source.horizon t' x).eqSymm (.eqRefl zero)).eqSymm
      guards.andE₂.andE₂)

/-- **The grid guards of the head of the last real window from the grid guards of the real
continuation** at any stage `t'` and any argument floor `A' ≥ 32·tt(x)`. -/
theorem foot_head_guards (g : Grid) (s₀ : Inputs) (c T P tt : PTm 1) (A' t' x : PTm n)
    (h : Γ ⊢[PRAAx] le (num 32*scalarAt tt x) A')
    (guards : Γ ⊢[PRAAx] gridGuards (nodeJoinStage g s₀ c T P) A' t' x) :
    Γ ⊢[PRAAx] gridGuards (nodeJoinStage g s₀ c T P) (num 32*scalarAt tt x) (scalarAt T x) x :=
  stage_guards_transfer (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)) _ (scalarAt T x) t' x
    (grid_guards_mono (nodeJoinStage g s₀ c T P) _ A' t' x h guards)

/-- **The offset guard of the kernel grid of the continuation**: the offset at every stage datum is
at most the dyadic denominator of the stage zero. -/
theorem foot_head_offset (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt (nodeJoinStage g s₀ c T P).offset (pairT t x))
      (nodeDen (nodeJoinStage g s₀ c T P) (pairT zero x)) :=
  let g₀ := anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)
  le_congr (at_stage g₀.offset t x).eqSymm
    (congrAp2 powF (at_stage g₀.gridClock zero x) (.eqRefl two)).eqSymm
    (anchor_offset_room (nodeGrid g s₀ c T P) (nodeExp g s₀) x (node_anchor_room g s₀ c T P x))

#print axioms grid_guards_mono
#print axioms stage_guards_transfer
#print axioms foot_head_guards
#print axioms foot_head_offset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootHeadGuards
