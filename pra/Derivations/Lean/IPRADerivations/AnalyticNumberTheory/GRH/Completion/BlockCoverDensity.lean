import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockCoverStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockCoverFloor

/-!
# The density inputs and the grid guards of the stage family from the base grid

`ActualScheduleAssembly.concrete_pole_contradiction` takes, for a grid `g`, the density inputs
`sourceReady g (t, x)` and `nearRows g N_t (t, x)` at every stage `t < T` of the concrete schedule
(`N_t` the window of the stage `t` at its demand), the same two at the stage `T`, and the three
conditions `gridGuards` of the far-node guard at every stage `t < T`.

For the stage family `g = ActualScheduleFamily.stageGrid g₀` of a base grid `g₀` all of them
follow from three statements about `g₀` at the base datum `x` alone. With `F₀` the argument floor
of the stage zero (`BlockCoverFloor.scheduleFloor cap extra T P 0 x`) and
`W₀ = firstWindow g₀ F₀ x = 2 ^ (baseDoublings g₀ F₀ x) · b₀` the largest window on the schedule:

* `ready : sourceReady g₀ x`;
* `rows : nearRows g₀ W₀ x`, the near rows of the base grid on the largest window;
* `room : gridRoom g₀ F₀ x`, i.e. `1 ≤ u₀` and `2 · 2 ^ (baseDoublings g₀ F₀ x) · (b₀ · m₀) ≤ H₀!`.

The windows of all stages are at most `W₀` (`BlockCoverFloor.stage_window_le`, `final_window_le`),
the near rows of a window give those of every shorter window (`ActualLaplaceFloor.near_prefix`),
and the near rows and the source of the stage grid at `(t, x)` are those of `g₀` at `x`
(`BlockCoverStage.near_rows_stage`, `ActualScheduleFamily.source_ready_stage`).

Results (arbitrary terms, arbitrary context):

* `stage_density`: `densityInputs (stageGrid g₀) …` at one stage `t < T` of the schedule;
* `schedule_density`, `schedule_guards`: the hypotheses `density` and `guards` of
  `concrete_pole_contradiction` (under the binder of `onSchedule`) for `g = stageGrid g₀`;
* `final_density`: `sourceReady` and `nearRows` at the stage `T` at the final demand `P`;
* `stage_pole_contradiction`: `concrete_pole_contradiction` for `stageGrid g₀` with the
  hypotheses `density`, `guards`, `hs`, `hn` replaced by `ready`, `rows`, `room`.

Not proved here: `ready`, `rows`, `room` on the base grid (`BlockCoverPole` derives `rows` for a
block grid from the cofinal near bound), and the remaining hypotheses of
`concrete_pole_contradiction`, unchanged: the germ inputs (`germs`, `hC₀`, `initial`, `hC`, `hcan`,
`germ`), the quadrature overlap `overlap`, the final demand `5 ≤ P` and the pole test `hc`,
`witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverDensity

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualLaplaceFloor (near_prefix)
open ActualScheduleAssembly (densityInputs germInputs onSchedule quadratureOverlap concrete_pole_contradiction)
open ActualScheduleClock (capProgram tail demand degreeProgram)
open ActualScheduleFamily (source_ready_stage stageGrid)
open ActualScheduleWindow (windowProgram gridGuards)
open BlockCoverFloor
  (firstWindow subst_firstWindow gridRoom subst_gridRoom scheduleFloor subst_scheduleFloor
    stage_window_le final_window_le stage_guards)
open BlockCoverStage (near_rows_stage subst_nearRows)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open PrimeRemainderDyadicLaplaceQuadrature
  (Grid argumentBody nearRows sourceReady subst_sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The largest window of the schedule ending with the demand `P` at the stage `T`. -/
abbrev largestWindow (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P x : PTm n) : PTm n :=
  firstWindow g₀ (scheduleFloor cap extra T P zero x) x

/-- **The density inputs of one stage.** At a stage `t < T` of the schedule, the density inputs of
the stage family at its window, from the source and the near rows of the base grid on the largest
window. -/
theorem stage_density (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P t x : PTm n)
    (ht : Γ ⊢[PRAAx] lt t T)
    (ready : Γ ⊢[PRAAx] sourceReady g₀ x)
    (rows : Γ ⊢[PRAAx] nearRows g₀ (largestWindow g₀ cap extra T P x) x) :
    Γ ⊢[PRAAx] densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) cap) (demand cap extra) t
      (horizon (demand cap extra) T P (succ t) x) x :=
  .andI (source_ready_stage g₀ t x ready)
    (near_rows_stage g₀ _ t x
      (near_prefix g₀ _ _ x (stage_window_le g₀ cap extra T P t x ht) rows))

/-- The density inputs of the stage `T` at the final demand `P`. -/
theorem final_density (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P x : PTm n)
    (ready : Γ ⊢[PRAAx] sourceReady g₀ x)
    (rows : Γ ⊢[PRAAx] nearRows g₀ (largestWindow g₀ cap extra T P x) x) :
    Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT T x) ⋏
      nearRows (stageGrid g₀) (inst3 (windowProgram (stageGrid g₀) cap) T P x) (pairT T x) :=
  .andI (source_ready_stage g₀ T x ready)
    (near_rows_stage g₀ _ T x (near_prefix g₀ _ _ x (final_window_le g₀ cap extra T P x) rows))

/-- The three statements on the base grid, moved under the binder of the stage. -/
private theorem shifted_base (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P x : PTm n)
    (ready : Γ ⊢[PRAAx] sourceReady g₀ x)
    (rows : Γ ⊢[PRAAx] nearRows g₀ (largestWindow g₀ cap extra T P x) x)
    (room : Γ ⊢[PRAAx] gridRoom g₀ (scheduleFloor cap extra T P zero x) x) :
    let Δ := lt (var 0) (Syn.shift T) :: Γ.map Fm.shift
    (Δ ⊢[PRAAx] sourceReady g₀ (Syn.shift x)) ∧
      (Δ ⊢[PRAAx] nearRows g₀ (largestWindow g₀ cap extra (Syn.shift T) (Syn.shift P) (Syn.shift x))
        (Syn.shift x)) ∧
      (Δ ⊢[PRAAx] gridRoom g₀
        (scheduleFloor cap extra (Syn.shift T) (Syn.shift P) zero (Syn.shift x)) (Syn.shift x)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Fm.shift, subst_sourceReady, Syn.shift] using ready.shift.wk
  · simpa only [Fm.shift, subst_nearRows, largestWindow, subst_firstWindow, subst_scheduleFloor,
      PTm.subst_zero, Syn.shift] using rows.shift.wk
  · simpa only [Fm.shift, subst_gridRoom, subst_scheduleFloor, PTm.subst_zero, Syn.shift] using
      room.shift.wk

/-- **The density inputs on the schedule** (the hypothesis `density` of
`concrete_pole_contradiction` for the stage family). -/
theorem schedule_density (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P x : PTm n)
    (ready : Γ ⊢[PRAAx] sourceReady g₀ x)
    (rows : Γ ⊢[PRAAx] nearRows g₀ (largestWindow g₀ cap extra T P x) x)
    (room : Γ ⊢[PRAAx] gridRoom g₀ (scheduleFloor cap extra T P zero x) x) :
    Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
        (Syn.shift x)) := by
  obtain ⟨ready', rows', -⟩ := shifted_base g₀ cap extra T P x ready rows room
  exact .allI (.impI (stage_density g₀ cap extra (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)
    Prf.hyp0 ready' rows'))

/-- **The grid guards on the schedule** (the hypothesis `guards` of `concrete_pole_contradiction`
for the stage family). -/
theorem schedule_guards (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P x : PTm n)
    (ready : Γ ⊢[PRAAx] sourceReady g₀ x)
    (rows : Γ ⊢[PRAAx] nearRows g₀ (largestWindow g₀ cap extra T P x) x)
    (room : Γ ⊢[PRAAx] gridRoom g₀ (scheduleFloor cap extra T P zero x) x) :
    Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g₀)
        (num 32*tail cap (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (Syn.shift x))
        (var 0) (Syn.shift x)) := by
  obtain ⟨-, -, room'⟩ := shifted_base g₀ cap extra T P x ready rows room
  exact .allI (.impI (stage_guards g₀ cap extra (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)
    Prf.hyp0 room'))

/-- **The finite pole argument on the stage family, with the density inputs and the grid guards
read from the base grid.** `concrete_pole_contradiction` for `stageGrid g₀`, with its hypotheses
`density`, `guards`, `hs`, `hn` replaced by `sourceReady g₀ x`, the near rows of `g₀` on the
largest window, and `gridRoom g₀ F₀ x`. -/
theorem stage_pole_contradiction (g₀ : Grid) (phase cap : PTm 2) (extra G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (ready : Γ ⊢[PRAAx] sourceReady g₀ x)
    (rows : Γ ⊢[PRAAx] nearRows g₀ (largestWindow g₀ cap extra T P x) x)
    (room : Γ ⊢[PRAAx] gridRoom g₀ (scheduleFloor cap extra T P zero x) x)
    (germs : Γ ⊢[PRAAx] onSchedule T
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (overlap : Γ ⊢[PRAAx] onSchedule T
      (quadratureOverlap (stageGrid g₀) (windowProgram (stageGrid g₀) cap) degreeProgram (demand cap extra)
        (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
        (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram (stageGrid g₀) cap) zero (horizon (demand cap extra) T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x) (horizon (demand cap extra) T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (stageGrid g₀) cap) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀)))
        (inst3 (windowProgram (stageGrid g₀) cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  have last := final_density g₀ cap extra T P x ready rows
  concrete_pole_contradiction (stageGrid g₀) phase cap extra G T P x B φ
    (schedule_density g₀ cap extra T P x ready rows room) germs overlap
    (schedule_guards g₀ cap extra T P x ready rows room) hC₀ initial last.andE₁ last.andE₂ hC hcan germ
    hP hc witness

#print axioms stage_density
#print axioms schedule_density
#print axioms schedule_guards
#print axioms stage_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverDensity
