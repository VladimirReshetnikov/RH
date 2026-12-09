import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockCoverDensity

/-!
# The density inputs of the anchored windows from the near rows of the base grid

`SplitChainPole.anchored_pole_contradiction` takes the density inputs of the UNANCHORED stage family
`stageGrid G` of a base grid `G` on the ANCHORED windows
`N_t = windowProgram (anchoredStage G r) cap (t, p_t, x)`: on the schedule (cap `cap`, slack `extra`,
demand `D = demand cap extra`, final stage `T`, final demand `P`, demands `p_t`)

  `sourceReady (stageGrid G) (t, x)`  and  `nearRows (stageGrid G) N_t (t, x)`,

at every stage `t < T` (`density`) and at the stage `T` (`hs`, `hn`).

The anchored window of an argument floor `A` is `windowAt (anchoredStage G r) A x =
2^(D_A) · 2^(c + r)` (`c` the dyadic clock of `G`); it is nondecreasing in `A`, and the argument
floors of the schedule are at most the floor `F₀` of the stage zero (`BlockCoverFloor.floor_below`).
So all the anchored windows of the schedule are prefixes of the anchored window of any bound
`A ≥ F₀`, and the near rows of `G` on that one window give all the density inputs
(`ActualLaplaceFloor.near_prefix`, `BlockCoverStage.near_rows_stage`).

Results (arbitrary terms, arbitrary context):

* `anchored_window_le`: for `t ≤ T`, the anchored window of the stage `t` at its demand is at most
  `windowAt (anchoredStage G r) A x`, if `F₀ ≤ A`;
* `anchored_stage_density`: the density inputs at one stage `t < T`;
* `anchored_schedule_density`: the hypothesis `density` of `anchored_pole_contradiction`;
* `anchored_final_density`: its hypotheses `hs ⋏ hn` at the stage `T`.

Not proved here: `sourceReady G x`, the near rows of `G` on `windowAt (anchoredStage G r) A x`, and
`F₀ ≤ A` are hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockJoinWindows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step horizon_final)
open ActualLaplaceFloor (near_prefix)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand)
open ActualScheduleFamily (stageGrid source_ready_stage)
open ActualScheduleWindow (windowAt subst_windowAt windowProgram window_at window_mono)
open AnchoredChainGrid (anchoredStage)
open BlockCoverFloor (scheduleFloor subst_scheduleFloor floor_below)
open BlockCoverStage (near_rows_stage subst_nearRows)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nearRows sourceReady subst_sourceReady)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The anchored windows of the schedule are prefixes of the anchored window of a bound `A` of
the floor of the stage zero.** -/
theorem anchored_window_le (G : Grid) (r : PTm 1) (cap : PTm 2) (extra : PTm 3) (T P t x A : PTm n)
    (ht : Γ ⊢[PRAAx] le t T) (hF : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) A) :
    Γ ⊢[PRAAx] le (inst3 (windowProgram (anchoredStage G r) cap) t (horizon (demand cap extra) T P t x) x)
      (windowAt (anchoredStage G r) A x) := by
  rw [window_at]
  exact window_mono (anchoredStage G r) _ _ x (floor_below cap extra T P t x A ht hF)

/-- **The density inputs of one stage `t < T` on the anchored window.** -/
theorem anchored_stage_density (G : Grid) (r : PTm 1) (cap : PTm 2) (extra : PTm 3) (T P t x A : PTm n)
    (ht : Γ ⊢[PRAAx] lt t T)
    (ready : Γ ⊢[PRAAx] sourceReady G x)
    (rows : Γ ⊢[PRAAx] nearRows G (windowAt (anchoredStage G r) A x) x)
    (hF : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) A) :
    Γ ⊢[PRAAx] densityInputs (stageGrid G) (windowProgram (anchoredStage G r) cap) (demand cap extra) t
      (horizon (demand cap extra) T P (succ t) x) x :=
  .andI (source_ready_stage G t x ready)
    (near_rows_stage G _ t x (near_prefix G _ _ x
      (le_congr (congrInst3 (windowProgram (anchoredStage G r) cap) (.eqRefl t)
          (horizon_step (demand cap extra) T P t x ht) (.eqRefl x)) (.eqRefl _)
        (anchored_window_le G r cap extra T P t x A (le_of_lt ht) hF)) rows))

/-- **The density inputs of the stage `T` at the final demand `P` on the anchored window.** -/
theorem anchored_final_density (G : Grid) (r : PTm 1) (cap : PTm 2) (extra : PTm 3) (T P x A : PTm n)
    (ready : Γ ⊢[PRAAx] sourceReady G x)
    (rows : Γ ⊢[PRAAx] nearRows G (windowAt (anchoredStage G r) A x) x)
    (hF : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) A) :
    Γ ⊢[PRAAx] sourceReady (stageGrid G) (pairT T x) ⋏
      nearRows (stageGrid G) (inst3 (windowProgram (anchoredStage G r) cap) T P x) (pairT T x) :=
  .andI (source_ready_stage G T x ready)
    (near_rows_stage G _ T x (near_prefix G _ _ x
      (le_congr (congrInst3 (windowProgram (anchoredStage G r) cap) (.eqRefl T)
          (horizon_final (demand cap extra) T P x) (.eqRefl x)) (.eqRefl _)
        (anchored_window_le G r cap extra T P T x A (le_refl T) hF)) rows))

/-- **The density inputs on the schedule** (the hypothesis `density` of
`SplitChainPole.anchored_pole_contradiction`). -/
theorem anchored_schedule_density (G : Grid) (r : PTm 1) (cap : PTm 2) (extra : PTm 3) (T P x A : PTm n)
    (ready : Γ ⊢[PRAAx] sourceReady G x)
    (rows : Γ ⊢[PRAAx] nearRows G (windowAt (anchoredStage G r) A x) x)
    (hF : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) A) :
    Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid G) (windowProgram (anchoredStage G r) cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
        (Syn.shift x)) := by
  have ready' : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx] sourceReady G (Syn.shift x) := by
    simpa only [Fm.shift, subst_sourceReady, Syn.shift] using ready.shift.wk
  have rows' : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx]
      nearRows G (windowAt (anchoredStage G r) (Syn.shift A) (Syn.shift x)) (Syn.shift x) := by
    simpa only [Fm.shift, subst_nearRows, subst_windowAt, Syn.shift] using rows.shift.wk
  have hF' : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (scheduleFloor cap extra (Syn.shift T) (Syn.shift P) zero (Syn.shift x)) (Syn.shift A) := by
    simpa only [Fm.shift, subst_le, subst_scheduleFloor, PTm.subst_zero, Syn.shift] using hF.shift.wk
  exact .allI (.impI (anchored_stage_density G r cap extra (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)
    (Syn.shift A) Prf.hyp0 ready' rows' hF'))

#print axioms anchored_window_le
#print axioms anchored_stage_density
#print axioms anchored_final_density
#print axioms anchored_schedule_density

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockJoinWindows
