import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SubstPairPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpPole

/-!
# The schedule inputs of the stage family read from the block grid at the nodes

Two chains of modules feed the same finite pole contradiction
(`ActualScheduleAssembly.concrete_pole_contradiction`) on the stage family `stageGrid g₀` of a base
grid `g₀`:

* the density chain (`BlockCover*`, `BlockGrid*`, `BlockNodes*`, `SubstPairPole`) proves the density
  inputs for the frozen block grid `g₀ = nodesGrid g s₀ cap extra T P` from the cofinal near bound,
  but it does so inside its pole theorem and never exposes them;
* the continuation chain (`KernelExpPole.representative_stage_pole_contradiction`) takes the density
  inputs on the schedule, the grid guards on the schedule, and `sourceReady`, `nearRows` at the stage
  `T` as hypotheses, for an arbitrary base grid.

This module extracts the first chain as statements that the second can consume. With `F₀` the
argument floor of the stage zero of the schedule, `W₀` the largest window (`nodesWindow`), and the
programs `T, P` of the datum read at `x`:

* `nodes_base_inputs`: `sourceReady g₀ x`, `nearRows g₀ W₀ x` and `gridRoom g₀ F₀ x` for
  `g₀ = nodesGrid g s₀ cap extra T P`, from the two source guards of `s₀` at `x`, `1 ≤ M` and the
  scalar inequality `scalarAtCutoff` at the nodes of `W₀`, and the positivity `1 ≤ u(x)`, `1 ≤ v(x)`
  of the shift of `g`. This is the argument of `BlockNodesPole` and `BlockGridPole` stopped before
  the pole contradiction;
* `nodes_schedule_inputs`: the hypotheses `density`, `guards` and `hs ⋏ hn` of the continuation
  chain for the stage family of `g₀`, for every cap program `cap` and slack program `extra`;
* `nodes_offset_room_false`: the offset guard `offsetRoom g₀ x` (`o₀ ≤ b₀`) of the continuation
  chain refutes itself on `g₀`. The frozen grid places its first node at the cutoff
  `n₀ = 2 ^ (e M_b)` with `e ≥ 62501` (`BlockGridChoice.first_cutoff_eq`), through the offset
  `o₀ = b₀ (n₀ ∸ 2)`; since `n₀ ≥ 4`, `o₀ ≥ 2 b₀ > b₀`.

The last result is the point where the two chains diverge: the Taylor radius of the continuation
chain bounds the half argument `(u/v) ln(N_i/b₀) / 2` of a window that starts at the dyadic origin
(`N_0 ≤ 2 b₀`), while the near rows of the density chain exist only for windows whose node cutoffs
lie above the cutoff floor of the cofinal near bound, i.e. far from the origin.

Not proved here: the hypotheses of `nodes_base_inputs` (the two source guards, `1 ≤ M` and the
scalar inequality at the nodes, `1 ≤ u(x)`, `1 ≤ v(x)`) are explicit arguments. Nothing else is
assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContinuationAssemblyInputs

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand tail)
open ActualScheduleFamily (baseDoublings stageGrid)
open ActualScheduleWindow (windowProgram gridGuards)
open BlockCoverDensity (final_density schedule_density schedule_guards)
open BlockCoverFloor (base_doublings_mono gridRoom scheduleFloor)
open BlockCoverPole (block_largest_rows largestDoublings)
open BlockGridChoice
  (blockNumber block_number_at chosenClock chosenGrid chosen_cutoff_cap chosen_demand_room chosen_low
    chosen_start_room exponent_two frozenGrid offset_at representative representative_at scaleExponent)
open BlockGridPole (left_modulus_of_guard)
open BlockGridRoom (frozen_ready frozen_room)
open BlockNodesGuard (blockFloor cofinalGuard demandProgram demand_floor node_guards)
open BlockNodesPole (nodesGrid nodesWindow scalarAtNodes)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (cutoffCoordinate guardRows scalarAtCutoff)
open NodeArgumentsHarmonic (offsetRoom)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nearRows sourceReady)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SlackScheduleProgram (le_monus_of_add_le)
open SubstPairLemmas (subst_pair_scale_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- **The three statements on the frozen block grid at the datum**: its source is ready, it has the
near rows on the largest window of the schedule, and the factorial horizon pays the largest
window. -/
theorem nodes_base_inputs (g : Grid) (s₀ : Inputs) (M : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (T P : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (nodesGrid g s₀ cap extra T P) (le one M)
      (nodesWindow g s₀ cap extra T P x) x)
    (scalar : Γ ⊢[PRAAx] scalarAtNodes g s₀ M cap extra T P x)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    (Γ ⊢[PRAAx] sourceReady (nodesGrid g s₀ cap extra T P) x) ∧
      (Γ ⊢[PRAAx] nearRows (nodesGrid g s₀ cap extra T P) (nodesWindow g s₀ cap extra T P x) x) ∧
      (Γ ⊢[PRAAx] gridRoom (nodesGrid g s₀ cap extra T P)
        (scheduleFloor cap extra (scalarAt T x) (scalarAt P x) zero x) x) := by
  have all : [cofinalGuard g s₀ M] ⊢[PRAAx]
      (source (liftInputs s₀).leftModulus (liftInputs s₀).twist ⋏
        source (liftInputs s₀).rightModulus (liftInputs s₀).twist ⋏
        le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g))) cutoffCoordinate ⋏
        le one M ⋏ scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M) := Prf.hyp0
  have guard := node_guards subst_pair_scale_floor g s₀ (demandProgram cap extra T P) M
    (nodesWindow g s₀ cap extra T P x) x srcF srcG unitAtNodes scalar
  have hd : Γ ⊢[PRAAx] le
      (largestDoublings (chosenGrid g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) s₀
        (representative g (demandProgram cap extra T P) (blockFloor g s₀)) cap extra
        (scalarAt T x) (scalarAt P x) x)
      (baseDoublings g (scalarAt (demandProgram cap extra T P) x) x) :=
    base_doublings_mono (frozenGrid g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) _ _ x
      (demand_floor cap extra T P x)
  have below : Γ ⊢[PRAAx] le
      (succ (largestDoublings (chosenGrid g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) s₀
        (representative g (demandProgram cap extra T P) (blockFloor g s₀)) cap extra
        (scalarAt T x) (scalarAt P x) x))
      (scalarAt (blockNumber g (demandProgram cap extra T P) (blockFloor g s₀)) x) := by
    rw [block_number_at]; exact Order.succ_le_succ (le_trans hd (le_add_right _ _))
  refine ⟨?_, ?_, ?_⟩
  · exact frozen_ready g s₀ (demandProgram cap extra T P) (blockFloor g s₀) x
      (left_modulus_of_guard (frozenGrid g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) s₀
        (cofinalGuard g s₀ M) _ x all.andE₁ guard
        (Common.one_le_mul _ _ (pw_one_le Common.one_le_two _) (pw_one_le Common.one_le_two _))) hv
  · exact block_largest_rows (chosenGrid g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) s₀
      (representative g (demandProgram cap extra T P) (blockFloor g s₀)) M (cofinalGuard g s₀ M)
      cap extra (scalarAt T x) (scalarAt P x) x
      all.andE₁ all.andE₂.andE₁ all.andE₂.andE₂.andE₁ all.andE₂.andE₂.andE₂.andE₁
      all.andE₂.andE₂.andE₂.andE₂ guard
      (chosen_cutoff_cap g s₀ (demandProgram cap extra T P) (blockFloor g s₀) _ x hd)
      (chosen_low g s₀ (demandProgram cap extra T P) (blockFloor g s₀) x)
      (chosen_start_room g s₀ (demandProgram cap extra T P) (blockFloor g s₀) x)
      (chosen_demand_room g s₀ (demandProgram cap extra T P) (blockFloor g s₀) _ x hd)
  · exact frozen_room g s₀ (demandProgram cap extra T P) (blockFloor g s₀) _ x hu below

/-- **The schedule inputs of the continuation chain on the frozen block grid**: the density inputs
of every stage `t < T(x)`, the grid guards of every stage `t < T(x)`, and the source and the near
rows of the stage `T(x)` at the final demand `P(x)`, for the stage family of
`nodesGrid g s₀ cap extra T P`. -/
theorem nodes_schedule_inputs (g : Grid) (s₀ : Inputs) (M : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (T P : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (nodesGrid g s₀ cap extra T P) (le one M)
      (nodesWindow g s₀ cap extra T P x) x)
    (scalar : Γ ⊢[PRAAx] scalarAtNodes g s₀ M cap extra T P x)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    (Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (densityInputs (stageGrid (nodesGrid g s₀ cap extra T P))
        (windowProgram (stageGrid (nodesGrid g s₀ cap extra T P)) cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift (scalarAt T x)) (Syn.shift (scalarAt P x)) (succ (var 0))
          (Syn.shift x))
        (Syn.shift x))) ∧
    (Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (gridGuards (stageGrid (nodesGrid g s₀ cap extra T P))
        (num 32*tail cap (var 0)
          (horizon (demand cap extra) (Syn.shift (scalarAt T x)) (Syn.shift (scalarAt P x)) (succ (var 0))
            (Syn.shift x))
          (Syn.shift x))
        (var 0) (Syn.shift x))) ∧
    (Γ ⊢[PRAAx] sourceReady (stageGrid (nodesGrid g s₀ cap extra T P)) (pairT (scalarAt T x) x) ⋏
      nearRows (stageGrid (nodesGrid g s₀ cap extra T P))
        (inst3 (windowProgram (stageGrid (nodesGrid g s₀ cap extra T P)) cap) (scalarAt T x)
          (scalarAt P x) x)
        (pairT (scalarAt T x) x)) := by
  obtain ⟨ready, rows, room⟩ :=
    nodes_base_inputs g s₀ M cap extra T P x srcF srcG unitAtNodes scalar hu hv
  exact ⟨schedule_density _ cap extra _ _ x ready rows room,
    schedule_guards _ cap extra _ _ x ready rows room, final_density _ cap extra _ _ x ready rows⟩

/-- **The offset guard of the continuation chain fails on the frozen block grid.** The offset of
`nodesGrid g s₀ cap extra T P` is `b₀ (n₀ ∸ 2)` with `n₀ = 2 ^ (e M_b) ≥ 4`, so it exceeds the
dyadic denominator `b₀`, and `offsetRoom` (`o₀ ≤ b₀`) derives every formula. -/
theorem nodes_offset_room_false (g : Grid) (s₀ : Inputs) (cap : PTm 2) (extra : PTm 3)
    (T P : PTm 1) (x : PTm n) (φ : Fm PTm n)
    (h : Γ ⊢[PRAAx] offsetRoom (nodesGrid g s₀ cap extra T P) x) : Γ ⊢[PRAAx] φ := by
  have h' : Γ ⊢[PRAAx] le
      (pw two (scalarAt (chosenClock g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) x)*
        monus (scalarAt (representative g (demandProgram cap extra T P) (blockFloor g s₀)) x) two)
      (pw two (scalarAt (chosenClock g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) x)) := by
    rw [← offset_at g s₀ (demandProgram cap extra T P) (blockFloor g s₀) x]; exact h
  have hE : Γ ⊢[PRAAx] le two (scalarAt (scaleExponent g) x) := exponent_two g x
  have hM : Γ ⊢[PRAAx] le one (scalarAt (blockNumber g (demandProgram cap extra T P) (blockFloor g s₀)) x) := by
    rw [block_number_at]; exact Common.one_le_succ _
  have hexp : Γ ⊢[PRAAx] le two (scalarAt (scaleExponent g) x*
      scalarAt (blockNumber g (demandProgram cap extra T P) (blockFloor g s₀)) x) := by
    ipra_le sl hE*𝔞 (scalarAt (blockNumber g (demandProgram cap extra T P) (blockFloor g s₀)) x)+2*sl hM
  have four : Γ ⊢[PRAAx] pw two two ≐ two+two :=
    ((pw_succ two one).eqTrans (congrMul (pw_one two) (.eqRefl two))).eqTrans (by ipra_ring)
  have h4 : Γ ⊢[PRAAx] le (two+two)
      (scalarAt (representative g (demandProgram cap extra T P) (blockFloor g s₀)) x) := by
    rw [representative_at]
    exact le_congr four (.eqRefl _) (pw_le_pw_exp Common.one_le_two hexp)
  have hm := le_monus_of_add_le h4
  have hb : Γ ⊢[PRAAx] le one
      (pw two (scalarAt (chosenClock g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) x)) :=
    pw_one_le Common.one_le_two _
  exact not_succ_le_self
    (pw two (scalarAt (chosenClock g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) x)) φ
    (by ipra_le sl h'+𝔞 (pw two (scalarAt (chosenClock g s₀ (demandProgram cap extra T P) (blockFloor g s₀)) x))*sl hm+sl hb)

#print axioms nodes_base_inputs
#print axioms nodes_schedule_inputs
#print axioms nodes_offset_room_false

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContinuationAssemblyInputs
