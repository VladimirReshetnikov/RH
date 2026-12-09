import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockNodesLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockGridPole

/-!
# The demand bound, the block floor and the cofinal guards at the nodes of the chosen grid

`BlockGridPole.chosen_pole_contradiction` works with the grid `chosenGrid g s₀ F L` of
`BlockGridChoice`, for a demand bound `F` and a block floor `L` (programs of the datum), and keeps
as hypotheses the guards of the cofinal near bound in a context `[Q]` together with `Q` at every
node of the largest window, and `hF : F₀ ≤ F(x)`. This module makes the two choices and derives the
guard at the nodes.

## The choices

* **The demand bound** `F = demandProgram cap extra T P`: the argument floor of the stage zero of
  the schedule, `scheduleFloor cap extra T P 0`, read as a program of the datum. This requires the
  final stage `T` and the final demand `P` to be programs of the datum (`T, P : PTm 1`, used at
  `T(x)`, `P(x)`); the cap `cap` and the slack `extra` are closed programs. None of these reads the
  grid, so there is no circularity: `F` is fixed before the grid, and the grid reads `F`.
  `demand_at`: `F(x) = F₀`, so `hF` holds by reflexivity (`demand_floor`).
* **The block floor** `L = blockFloor g s₀ = cutoffWithPlaces s₀ (j + 1)`: the cutoff floor of the
  cofinal near bound for `s₀` at the near exponent of `g`.
* **The guard** `Q = nodeGuard (liftInputs s₀) (lift (j + 1)) M`: the conjunction of the five
  hypotheses of the cofinal near bound in the packed input `(k, x)` (`NearRowsBlockGrid`), so that
  the five hypotheses in the context `[Q]` hold by projection.

## Results (arbitrary terms, arbitrary context)

* `floor_le_node`: every node cutoff of the frozen grid is at least `L(x)`:
  `L ≤ M_b = D + L + 1 < 2 ^ M_b ≤ 2 ^ (e M_b) = n₀ = k₀ ≤ k_i`;
* `node_guard_at`: `Q` at the packed input `(k_i, x)` of a node, from the two source guards of
  `s₀` at `x`, `1 ≤ M` and the scalar inequality at `(k_i, x)`; the cutoff floor at `(k_i, x)` is
  `cutoffWithPlaces s₀ (j + 1)` at `x` (`BlockNodesLift.floor_at_packed`), which is `L(x) ≤ k_i`;
* `node_guards`: `guardRows … Q W x` for every window `W`, from the source guards of `s₀` at `x`,
  `unitAtNodes` (`1 ≤ M` at every node) and `scalarAtNodes` (the scalar inequality at every node).

Not proved here: the two source guards of `s₀` at `x`, `1 ≤ M` at the nodes and the scalar
inequality `scalarAtCutoff` at the nodes are hypotheses; so is the syntactic substitution lemma
`substPair` of `PrimeRemainderPairScale.pairScaleFloor` (see `BlockNodesLift`), used to read the
lifted cutoff floor at the packed input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockNodesGuard

open_ipra
open LeanProofs.IPRA.Analysis
open BlockCoverFloor (scheduleFloor subst_scheduleFloor)
open BlockGridChoice
  (blockNumber block_number_at exponent_positive first_cutoff_eq frozenGrid representative_eq)
open BlockNodesLift (floor_at_packed source_at_packed subst_source)
open NearRowsBlockGrid (blockOrder cutoff_coordinate_at lift liftInputs nodeGuard)
open NearRowsCofinal (cutoffCoordinate guardRows scalarAtCutoff)
open NearRowsNodes (integer_cutoff_mono)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff)
open PrimeRemainderPairScale (pairScaleFloor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

/-! ### The two programs -/

/-- **The demand bound**: the argument floor of the stage zero of the schedule with final stage `T`
and final demand `P`, as a program of the datum. -/
def demandProgram (cap : PTm 2) (extra : PTm 3) (T P : PTm 1) : PTm 1 :=
  scheduleFloor cap extra T P zero (var 0)

/-- **The block floor**: the cutoff floor of the cofinal near bound for `s₀` at the near exponent
`j + 1` of `g`. -/
def blockFloor (g : Grid) (s₀ : Inputs) : PTm 1 := cutoffWithPlaces s₀ (blockOrder g)

/-- The guard of the cofinal near bound at the packed input `(k, x)`. -/
abbrev cofinalGuard (g : Grid) (s₀ : Inputs) (M : PTm 1) : Fm PTm 1 :=
  nodeGuard (liftInputs s₀) (lift (blockOrder g)) M

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem demand_at (cap : PTm 2) (extra : PTm 3) (T P : PTm 1) (x : PTm n) :
    scalarAt (demandProgram cap extra T P) x =
      scheduleFloor cap extra (scalarAt T x) (scalarAt P x) zero x := by
  simp only [demandProgram, scalarAt, subst_scheduleFloor, PTm.subst_zero, Syn.subst_var]

/-- **The demand bound bounds the floor of the stage zero**, by reflexivity. -/
theorem demand_floor (cap : PTm 2) (extra : PTm 3) (T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (scheduleFloor cap extra (scalarAt T x) (scalarAt P x) zero x)
      (scalarAt (demandProgram cap extra T P) x) := by rw [demand_at]; exact le_refl _

/-! ### The node cutoffs are above the block floor -/

/-- **Every node cutoff of the frozen grid is at least the block floor.** -/
theorem floor_le_node (g : Grid) (s₀ : Inputs) (F : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt (blockFloor g s₀) x)
      (integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) i x) := by
  have hL : Γ ⊢[PRAAx] le (scalarAt (blockFloor g s₀) x) (scalarAt (blockNumber g F (blockFloor g s₀)) x) := by
    rw [block_number_at]; ipra_le!
  have hpow : Γ ⊢[PRAAx] le (scalarAt (blockNumber g F (blockFloor g s₀)) x)
      (pw two (scalarAt (blockNumber g F (blockFloor g s₀)) x)) := by
    rw [block_number_at]; exact le_of_lt (lt_pw_two_self _)
  have hM := mul_le_mul_right (scalarAt (blockNumber g F (blockFloor g s₀)) x) (exponent_positive (Γ := Γ) g x)
  have exps : Γ ⊢[PRAAx] le (pw two (scalarAt (blockNumber g F (blockFloor g s₀)) x))
      (integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) zero x) := by
    ipra_rw [first_cutoff_eq g s₀ F (blockFloor g s₀) x, representative_eq g F (blockFloor g s₀) x]
    ipra_pow_le with [le_congr (one_mul _) (.eqRefl _) hM]
  exact le_trans (le_trans hL hpow) (le_trans exps (integer_cutoff_mono _ zero i x (zero_le i)))

/-! ### The guard at a node -/

/-- **The guard of the cofinal near bound at a node**, from the source guards of `s₀` at the datum,
`1 ≤ M` and the scalar inequality at the packed input of the node. -/
theorem node_guard_at
    (substPair : ∀ {k l : ℕ} (σ : Fin k → PTm l) (q m d J b : PTm k),
      Syn.subst σ (pairScaleFloor q m d J b) =
        pairScaleFloor (Syn.subst σ q) (Syn.subst σ m) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ b))
    (g : Grid) (s₀ : Inputs) (F M : PTm 1) (i x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (hM : Γ ⊢[PRAAx] (le one M).subst
      (fun _ => pairT (integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) i x) x))
    (scalar : Γ ⊢[PRAAx] (scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M).subst
      (fun _ => pairT (integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) i x) x)) :
    Γ ⊢[PRAAx] (cofinalGuard g s₀ M).subst
      (fun _ => pairT (integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) i x) x) := by
  let k := integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) i x
  have large' : Γ ⊢[PRAAx]
      (le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g))) cutoffCoordinate).subst
        (fun _ => pairT k x) := by
    simpa only [subst_le, scalarAt] using le_congr (floor_at_packed substPair s₀ (blockOrder g) k x).eqSymm
      (cutoff_coordinate_at k x).eqSymm (floor_le_node g s₀ F i x)
  exact .andI (source_at_packed s₀.leftModulus s₀.twist k x srcF)
    (.andI (source_at_packed s₀.rightModulus s₀.twist k x srcG) (.andI large' (.andI hM scalar)))

/-- **The guard of the cofinal near bound at every node of a window.** -/
theorem node_guards
    (substPair : ∀ {k l : ℕ} (σ : Fin k → PTm l) (q m d J b : PTm k),
      Syn.subst σ (pairScaleFloor q m d J b) =
        pairScaleFloor (Syn.subst σ q) (Syn.subst σ m) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ b))
    (g : Grid) (s₀ : Inputs) (F M : PTm 1) (W x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (frozenGrid g s₀ F (blockFloor g s₀)) (le one M) W x)
    (scalarAtNodes : Γ ⊢[PRAAx] guardRows (frozenGrid g s₀ F (blockFloor g s₀))
      (scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M) W x) :
    Γ ⊢[PRAAx] guardRows (frozenGrid g s₀ F (blockFloor g s₀)) (cofinalGuard g s₀ M) W x := by
  unfold guardRows
  ipra_enter [hi] with [srcF, srcG] using [subst_source, subst_scalarAt]
  exact node_guard_at substPair g s₀ F M (var 0) (Syn.shift x) srcF srcG
    (unitAtNodes.allOpen.wk.impE hi) (scalarAtNodes.allOpen.wk.impE hi)

#print axioms demand_floor
#print axioms floor_le_node
#print axioms node_guard_at
#print axioms node_guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockNodesGuard
