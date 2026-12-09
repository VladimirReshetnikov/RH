import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SubstPairLemmas
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleProgram

/-!
# The near rows on the whole continuation window inside one scale block

For the grid `oneFrozen g s₀ F` of `OneBlockChoice` (near order `j = ⌊D / 214⌋` chosen from the
doubling budget `D` of the demand bound `F`, first node at `n₀ = 2 ^ (e M)` in the block of index
`M = D + L + 1`, `L` the cutoff floor of the cofinal near bound at the order `j + 1`, cap
`n₀ + 2 ^ D n₀`) and its window `W = 2 ^ D · n₀ · b` (node cutoffs from `n₀` to `n₀ + 2 ^ D n₀`),
this module derives the near rows on the whole window from the cofinal near bound at the nodes.

## Results (arbitrary terms, arbitrary context)

* `one_guards`: the guard `cofinalGuard` (the five hypotheses of the cofinal near bound in the packed
  input) at every node of a window, from the two source guards of `s₀` at `x`, `1 ≤ M` and the
  scalar inequality `scalarAtCutoff` at the order `t = j + 1` at the nodes
  (`BlockNodesGuard.node_guards`, with `SubstPairLemmas.subst_pair_scale_floor`; the cutoff floor at
  the nodes holds because `M > L`);
* `one_block_rows`: **`nearRows (oneFrozen g s₀ F) W x`** from the same hypotheses
  (`NearRowsBlockGrid.near_rows_of_block_guard` with the cap and the block guards of
  `OneBlockChoice`);
* `one_block_inputs`: in addition `sourceReady (oneFrozen g s₀ F) x` (from `1 ≤ v(x)`) and the room
  condition `2 · W · m ≤ H!` of the window (`OneBlockRoom.one_room`);
* `slack_order`: the slack program `taylorSlack cap (stageGrid ·) ℓ` of the schedule is the same for
  `oneFrozen g s₀ F` and for `g` (by `rfl`): the slack reads only the shift `u/v`, so a demand bound
  `F` computed from the slack of `g` does not depend on the near order chosen from it.

## The order of the scalar inequality

The scalar inequality `scalarAtCutoff (liftInputs s₀) (lift t) M` is now needed at the order
`t = j + 1 = ⌊D / 214⌋ + 1`, which grows with the demand: `D = 2 + ⌊2 F v / u⌋` with `F` the argument
floor of the schedule. The cofinal estimate of the source is available for every order `t`, with a
cutoff floor `cutoffWithPlaces s₀ t` depending on `t`; this floor is the block floor `L`, and every
node cutoff is above it. So the inequality is used at an order that is a program of the datum, not a
fixed numeral.

Not proved here: the hypotheses of `one_block_rows` are explicit: the two source guards `srcF`,
`srcG` of `s₀` at `x`, `unitAtNodes` (`1 ≤ M` at the packed input of every node of the window) and
`scalar` (the scalar inequality at the order `j + 1` at the packed input of every node of the
window); `one_block_inputs` adds `hv : 1 ≤ v(x)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ActualScheduleFamily (stageGrid)
open BlockGridChoice (frozenGrid)
open BlockGridPole (left_modulus_of_guard)
open BlockGridRoom (frozen_ready)
open BlockNodesGuard (cofinalGuard node_guards)
open NearRowsBlockGrid (blockOrder lift liftInputs near_rows_of_block_guard)
open NearRowsCofinal (guardRows scalarAtCutoff)
open OneBlockChoice (oneFloor oneFrozen oneGrid oneRep oneWindow one_cap one_high one_low orderGrid rep_two)
open OneBlockRoom (one_room)
open PrimeRemainderCenterName (source)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nearRows sourceReady)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SlackScheduleProgram (taylorSlack)
open SubstPairLemmas (subst_pair_scale_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The order `t = j + 1` of the near bound on the grid. -/
abbrev oneOrder (g : Grid) (F : PTm 1) : PTm 1 := blockOrder (orderGrid g F)

/-- **The slack does not read the near order** (nor anything else the grid changes). -/
theorem slack_order (cap : PTm 2) (ℓ : PTm 1) (g : Grid) (s₀ : Inputs) (F : PTm 1) :
    taylorSlack cap (stageGrid (oneFrozen g s₀ F)) ℓ = taylorSlack cap (stageGrid g) ℓ := rfl

/-- The node guards of `oneFrozen` are those of the frozen grid of `BlockGridChoice`. -/
theorem rows_frozen (g : Grid) (s₀ : Inputs) (F : PTm 1) (G : Fm PTm 1) (W x : PTm n) :
    guardRows (oneFrozen g s₀ F) G W x =
      guardRows (frozenGrid (orderGrid g F) s₀ F (oneFloor g s₀ F)) G W x := rfl

/-- **The cofinal guard at every node of a window**, from the source guards at the datum, `1 ≤ M`
and the scalar inequality at the order `j + 1` at the nodes. -/
theorem one_guards (g : Grid) (s₀ : Inputs) (F M : PTm 1) (W x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (oneFrozen g s₀ F) (le one M) W x)
    (scalar : Γ ⊢[PRAAx] guardRows (oneFrozen g s₀ F)
      (scalarAtCutoff (liftInputs s₀) (lift (oneOrder g F)) M) W x) :
    Γ ⊢[PRAAx] guardRows (oneFrozen g s₀ F) (cofinalGuard (orderGrid g F) s₀ M) W x := by
  rw [rows_frozen] at unitAtNodes scalar ⊢
  exact node_guards subst_pair_scale_floor (orderGrid g F) s₀ F M W x srcF srcG unitAtNodes scalar

/-- **The near rows on the whole continuation window.** -/
theorem one_block_rows (g : Grid) (s₀ : Inputs) (F M : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (oneFrozen g s₀ F) (le one M) (oneWindow g s₀ F x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (oneFrozen g s₀ F)
      (scalarAtCutoff (liftInputs s₀) (lift (oneOrder g F)) M) (oneWindow g s₀ F x) x) :
    Γ ⊢[PRAAx] nearRows (oneFrozen g s₀ F) (oneWindow g s₀ F x) x :=
  near_rows_of_block_guard (oneGrid g s₀ F) s₀ (oneRep g s₀ F) M (oneWindow g s₀ F x) x
    (one_cap g s₀ F x) (one_guards g s₀ F M _ x srcF srcG unitAtNodes scalar)
    (one_low g s₀ F x) (one_high g s₀ F x)

/-- The window is nonempty. -/
theorem window_positive (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] lt zero (oneWindow g s₀ F x) :=
  Common.one_le_mul _ _ (pw_one_le Common.one_le_two _)
    (Common.one_le_mul _ _ (le_trans Common.one_le_two (rep_two g s₀ F x)) (pw_one_le Common.one_le_two _))

/-- **The inputs of the quadrature on the whole continuation window**: the source is ready, the
near rows hold on the window, and the factorial horizon pays the window. -/
theorem one_block_inputs (g : Grid) (s₀ : Inputs) (F M : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (oneFrozen g s₀ F) (le one M) (oneWindow g s₀ F x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (oneFrozen g s₀ F)
      (scalarAtCutoff (liftInputs s₀) (lift (oneOrder g F)) M) (oneWindow g s₀ F x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] sourceReady (oneFrozen g s₀ F) x ⋏ nearRows (oneFrozen g s₀ F) (oneWindow g s₀ F x) x ⋏
      le (two*(oneWindow g s₀ F x*meshScale (oneFrozen g s₀ F) x))
        (fact (scalarAt (oneFrozen g s₀ F).source.horizon x)) := by
  have all : [cofinalGuard (orderGrid g F) s₀ M] ⊢[PRAAx]
      (source (liftInputs s₀).leftModulus (liftInputs s₀).twist ⋏
        source (liftInputs s₀).rightModulus (liftInputs s₀).twist ⋏
        le (PrimeRemainderCofinalPlaces.cutoffWithPlaces (liftInputs s₀) (lift (oneOrder g F)))
          NearRowsCofinal.cutoffCoordinate ⋏
        le one M ⋏ scalarAtCutoff (liftInputs s₀) (lift (oneOrder g F)) M) := Prf.hyp0
  have guard := one_guards g s₀ F M _ x srcF srcG unitAtNodes scalar
  have hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x) :=
    left_modulus_of_guard (oneFrozen g s₀ F) s₀ (cofinalGuard (orderGrid g F) s₀ M) _ x all.andE₁ guard
      (window_positive g s₀ F x)
  exact .andI (frozen_ready (orderGrid g F) s₀ F (oneFloor g s₀ F) x hq hv)
    (.andI (one_block_rows g s₀ F M x srcF srcG unitAtNodes scalar) (one_room g s₀ F x))

#print axioms slack_order
#print axioms one_guards
#print axioms one_block_rows
#print axioms one_block_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockRows
