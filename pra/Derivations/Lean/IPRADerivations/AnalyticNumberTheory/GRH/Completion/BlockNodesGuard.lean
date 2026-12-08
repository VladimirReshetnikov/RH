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
      (scalarAt (demandProgram cap extra T P) x) := by
  rw [demand_at]
  exact le_refl _

/-! ### The node cutoffs are above the block floor -/

/-- **Every node cutoff of the frozen grid is at least the block floor.** -/
theorem floor_le_node (g : Grid) (s₀ : Inputs) (F : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt (blockFloor g s₀) x)
      (integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) i x) := by
  let L := scalarAt (blockFloor g s₀) x
  let D := ActualScheduleFamily.baseDoublings g (scalarAt F x) x
  let e := scalarAt (BlockGridChoice.scaleExponent g) x
  let Mb := scalarAt (blockNumber g F (blockFloor g s₀)) x
  have read : Mb = succ (D+L) := block_number_at g F (blockFloor g s₀) x
  have hL : Γ ⊢[PRAAx] le L Mb := by
    rw [read]
    exact le_trans (le_add_left L D) (le_succ_self _)
  have power : Γ ⊢[PRAAx] le Mb (pw two Mb) := by
    rw [read]
    exact le_of_lt (lt_pw_two_self (D+L))
  have scaled : Γ ⊢[PRAAx] le Mb (e*Mb) :=
    le_congr (one_mul Mb) (.eqRefl _) (mul_le_mul_right Mb (exponent_positive g x))
  have exps : Γ ⊢[PRAAx] le (pw two Mb) (pw two (e*Mb)) := pw_le_pw_exp Common.one_le_two scaled
  have first : Γ ⊢[PRAAx] pw two (e*Mb) ≐ integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) zero x :=
    (representative_eq g F (blockFloor g s₀) x).eqSymm.eqTrans
      (first_cutoff_eq g s₀ F (blockFloor g s₀) x).eqSymm
  have mono : Γ ⊢[PRAAx] le (integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) zero x)
      (integerCutoff (frozenGrid g s₀ F (blockFloor g s₀)) i x) :=
    integer_cutoff_mono _ zero i x (zero_le i)
  exact le_trans hL (le_trans power (le_trans exps (le_congr first.eqSymm (.eqRefl _) mono)))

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
  have floor := floor_at_packed (Γ := Γ) substPair s₀ (blockOrder g) k x
  have coord := cutoff_coordinate_at (Γ := Γ) k x
  have below : Γ ⊢[PRAAx] le (scalarAt (blockFloor g s₀) x) k := floor_le_node g s₀ F i x
  have large : Γ ⊢[PRAAx] le (scalarAt (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g))) (pairT k x))
      (scalarAt cutoffCoordinate (pairT k x)) :=
    le_congr floor.eqSymm coord.eqSymm below
  have large' : Γ ⊢[PRAAx]
      (le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g))) cutoffCoordinate).subst
        (fun _ => pairT k x) := by
    simpa only [subst_le, scalarAt] using large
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
  refine .allI (.impI ?_)
  have index : (lt (var 0) (Syn.shift W) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift W) :=
    Prf.hyp0
  have srcF' : Γ.map Fm.shift ⊢[PRAAx]
      source (scalarAt s₀.leftModulus (Syn.shift x)) (scalarAt s₀.twist (Syn.shift x)) := by
    simpa only [Fm.shift, Syn.shift, subst_source, subst_scalarAt] using srcF.shift
  have srcG' : Γ.map Fm.shift ⊢[PRAAx]
      source (scalarAt s₀.rightModulus (Syn.shift x)) (scalarAt s₀.twist (Syn.shift x)) := by
    simpa only [Fm.shift, Syn.shift, subst_source, subst_scalarAt] using srcG.shift
  exact node_guard_at substPair g s₀ F M (var 0) (Syn.shift x) srcF'.wk srcG'.wk
    (unitAtNodes.allOpen.wk.impE index) (scalarAtNodes.allOpen.wk.impE index)

#print axioms demand_floor
#print axioms floor_le_node
#print axioms node_guard_at
#print axioms node_guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockNodesGuard
