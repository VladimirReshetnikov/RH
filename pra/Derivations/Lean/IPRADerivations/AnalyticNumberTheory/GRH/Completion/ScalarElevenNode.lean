import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinCap

/-!
# The node-source window with the scalar inequality at the constant eleven

`NodeSourceWindow` and `NodeJoinCap` ask, at the packed input `(k_i, x)` of every node `i` of a window,
for the scalar inequality `NearRowsCofinal.scalarAtCutoff` (`T ≤ W + 10·U`). The producers of the
determinant branch give `T ≤ W + 11·U` (`TerminalScalarReduction.scalar_of_terminal`,
`TerminalJoinCeiling.near_scalar_of_completion_ceiling_at_short_halves`), and the cofinal near bound
holds with the same conclusion from the eleven-version (`ScalarElevenCofinal.near_bound_of_scalar11`).
This module restates the node-level consumers with `ScalarElevenCofinal.scalarAtCutoff11`:

* `nodeGuard11`: the five hypotheses of the cofinal bound in the packed input, with the
  eleven-version (the counterpart of `NearRowsBlockGrid.nodeGuard`);
* `node_guard_fixed11`, `node_power_fixed11`: the guard and the cofinal near bound of the moving source
  at a node above the fixed floor `L = blockFloor gd s₀` (`NodeSourceWindow.node_guard_fixed`,
  `node_power_fixed`);
* `node_positive_window11`: positivity of the node-source weights and of the arguments of `gk` on every
  window (`NodeSourceWindow.node_positive_window`);
* `node_density_window11`: positivity of the node density on every window
  (`NodeJoinCap.node_density_window`).

Not proved here (explicit hypotheses, as in the originals): the two source guards of `s₀` at `x`; the
anchor floor `L(x) ≤ k_0`; the clock floor `v(x) ≤ logMin(s₀)(x)`; `1 ≤ v'(gk)(x)` for the arguments;
and at the packed input of every node of the window `1 ≤ M` (`unitAtNodes`) and the scalar inequality
`T ≤ W + 11·U` at the fixed order `j + 1` (`scalar`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positiveTerms)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff argumentBody argument_body_at)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsCofinal (cutoffCoordinate guardRows movingPower)
open NearRowsNodes (integer_cutoff_mono subst_integerCutoff)
open NearRowsBlockGrid (blockOrder cutoff_coordinate_at lift liftInputs)
open BlockNodesLift (floor_at_packed source_at_packed subst_source)
open BlockNodesGuard (blockFloor)
open SubstPairLemmas (subst_pair_scale_floor)
open AnchoredChainGrid (argument_positive_row)
open NodeSourceDensity (node_weight_positive node_weight_body_at node_density_positive)
open NodeSourceWindow (nodeWeights node_ready_at)
open NodeJoinCap (nodeDensityBody node_density_body_at)
open ScalarElevenCofinal (moving_power_at11 scalarAtCutoff11)

/-- The five hypotheses of the cofinal near bound as one formula in the packed input, with the scalar
inequality at the constant eleven. -/
def nodeGuard11 (s : Inputs) (t M : PTm 1) : Fm PTm 1 :=
  source s.leftModulus s.twist ⋏ source s.rightModulus s.twist ⋏
    le (cutoffWithPlaces s t) cutoffCoordinate ⋏ le one M ⋏ scalarAtCutoff11 s t M

/-- The guard of the eleven-version at the fixed order `j + 1` of the grid. -/
abbrev cofinalGuard11 (g : Grid) (s₀ : Inputs) (M : PTm 1) : Fm PTm 1 :=
  nodeGuard11 (liftInputs s₀) (lift (blockOrder g)) M

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The guard of the eleven-version at a node above the fixed floor.** -/
theorem node_guard_fixed11 (gd : Grid) (s₀ : Inputs) (M : PTm 1) (i x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor gd s₀) x) (integerCutoff gd zero x))
    (hM : Γ ⊢[PRAAx] (le one M).subst (fun _ => pairT (integerCutoff gd i x) x))
    (scalar : Γ ⊢[PRAAx] (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder gd)) M).subst
      (fun _ => pairT (integerCutoff gd i x) x)) :
    Γ ⊢[PRAAx] (cofinalGuard11 gd s₀ M).subst (fun _ => pairT (integerCutoff gd i x) x) := by
  let k := integerCutoff gd i x
  have large' : Γ ⊢[PRAAx]
      (le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder gd))) cutoffCoordinate).subst
        (fun _ => pairT k x) := by
    simpa only [subst_le, scalarAt] using
      le_congr (floor_at_packed subst_pair_scale_floor s₀ (blockOrder gd) k x).eqSymm
        (cutoff_coordinate_at k x).eqSymm (le_trans floor (integer_cutoff_mono gd zero i x (zero_le i)))
  exact .andI (source_at_packed s₀.leftModulus s₀.twist k x srcF)
    (.andI (source_at_packed s₀.rightModulus s₀.twist k x srcG) (.andI large' (.andI hM scalar)))

/-- **The cofinal near bound at a node above the fixed floor**, from the eleven-version. -/
theorem node_power_fixed11 (gd : Grid) (s₀ : Inputs) (M : PTm 1) (i x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor gd s₀) x) (integerCutoff gd zero x))
    (hM : Γ ⊢[PRAAx] (le one M).subst (fun _ => pairT (integerCutoff gd i x) x))
    (scalar : Γ ⊢[PRAAx] (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder gd)) M).subst
      (fun _ => pairT (integerCutoff gd i x) x)) :
    Γ ⊢[PRAAx] movingPower (liftInputs s₀) (lift (blockOrder gd)) (integerCutoff gd i x) x := by
  have all : [cofinalGuard11 gd s₀ M] ⊢[PRAAx]
      (source (liftInputs s₀).leftModulus (liftInputs s₀).twist ⋏
        source (liftInputs s₀).rightModulus (liftInputs s₀).twist ⋏
        le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder gd))) cutoffCoordinate ⋏
        le one M ⋏ scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder gd)) M) := Prf.hyp0
  exact moving_power_at11 (liftInputs s₀) (lift (blockOrder gd)) M (cofinalGuard11 gd s₀ M)
    all.andE₁ all.andE₂.andE₁ all.andE₂.andE₂.andE₁ all.andE₂.andE₂.andE₂.andE₁ all.andE₂.andE₂.andE₂.andE₂
    (integerCutoff gd i x) x (node_guard_fixed11 gd s₀ M i x srcF srcG floor hM scalar)

/-- **Positivity of the node-source quadrature on every window above a fixed floor**, from the
eleven-version at the nodes. -/
theorem node_positive_window11 (gd gk : Grid) (s₀ : Inputs) (M : PTm 1) (N x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor gd s₀) x) (integerCutoff gd zero x))
    (clock : Γ ⊢[PRAAx] le (scalarAt gd.gridClock x) (scalarAt s₀.logMin x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows gd (le one M) N x)
    (scalar : Γ ⊢[PRAAx] guardRows gd (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder gd)) M) N x) :
    Γ ⊢[PRAAx] positiveTerms (nodeWeights gd gk s₀) N x ⋏ positiveTerms (argumentBody gk) N x := by
  have hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x) := srcF.andE₁
  refine .andI ?_ ?_
  · unfold positiveTerms
    ipra_enter [hi] with [srcF, srcG, floor, clock, hq]
      using [subst_source, subst_scalarAt, subst_integerCutoff, PTm.subst_zero]
    rw [node_weight_body_at]
    exact node_weight_positive gd gk _ _ (var 0) _ (node_ready_at gd s₀ (var 0) _ clock hq)
      (node_power_fixed11 gd s₀ M (var 0) _ srcF srcG floor (unitAtNodes.allOpen.wk.impE hi)
        (scalar.allOpen.wk.impE hi))
  · unfold positiveTerms
    ipra_enter [hi] with [hv] using [subst_scalarAt]
    rw [argument_body_at]
    exact argument_positive_row gk (var 0) _ hv

/-- **Positivity of the node density on every window above the fixed floor**, from the
eleven-version at the nodes. -/
theorem node_density_window11 (g : Grid) (s₀ : Inputs) (M : PTm 1) (N x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor g s₀) x) (integerCutoff g zero x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows g (le one M) N x)
    (scalar : Γ ⊢[PRAAx] guardRows g (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M) N x) :
    Γ ⊢[PRAAx] positiveTerms (nodeDensityBody g s₀) N x := by
  have hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x) := srcF.andE₁
  unfold positiveTerms
  ipra_enter [hi] with [srcF, srcG, floor, clock, hq]
    using [subst_source, subst_scalarAt, subst_integerCutoff, PTm.subst_zero]
  rw [node_density_body_at]
  exact (node_density_positive g _ _ (var 0) _ (node_ready_at g s₀ (var 0) _ clock hq)
    (node_power_fixed11 g s₀ M (var 0) _ srcF srcG floor (unitAtNodes.allOpen.wk.impE hi)
      (scalar.allOpen.wk.impE hi))).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenNode
