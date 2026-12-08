import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleOnSchedule

/-!
# The actual Laplace continuation on the concrete schedule

The stage programs are those of `ActualScheduleClock` and `ActualScheduleWindow`, for a grid `g`,
a cap program `cap : PTm 2` of `(stage, datum)`, a slack program `extra : PTm 3` and an arbitrary
germ program `G : PTm 3`:

  `Bc = capProgram cap`,  `D = demand cap extra`,  `Dg = degreeProgram`,  `Nw = windowProgram g cap`.

At a stage `t` and a demand `k` of the stage `t+1` write `p = D(t,k,x)`, `N = Nw(t,p,x)`,
`M = Nw(t+1,k,x)`, `d = Dg(t,p,x)`, `C = G(t,p,x)`, `B = cap(t,x)`, `d' = Dg(t+1,k,x)`,
`C' = G(t+1,k,x)`, `y = (t,x)`, `y' = (t+1,x)`. The thirteen conjuncts of
`ActualLaplaceIteration.actualStageBody` are grouped by origin:

* `densityInputs`: `sourceReady g y`, `nearRows g N y`;
* `germInputs`: `length C = d+1`, canonical coefficients of `C`, `|C| ≤ B` on `|z| ≤ 4`,
  `length C' = d'+1`, the overlap `chartOverlap C' C (k+2)` of the two germs;
* `quadratureOverlap`: the overlap `chartOverlap F'_M F_M (k+2)` of the Taylor polynomials of the
  short window at the two stage data, `F'_M = buffer f h d' M y'`, `F_M = buffer f h d M y`;
* the five guards `M ≤ N`, `farNode g M y (32 · stepTail B (k+2))`, `2 · stepTail B (k+2) ≤ d+1`,
  `5(d+1) ≤ p`, `stepClock B (k+2) + 1 + (d+1) ≤ p`.

`scheduled_stage_body` derives `actualStageBody` from the first three groups and
`ActualScheduleWindow.gridGuards g (32 · stepTail B (k+2)) t x`. Four of the five guards have no
hypothesis; the far-node guard uses `sourceReady` and `gridGuards`.

* `stage_inputs_of_schedule`, `continuation_all_demands`: `ActualLaplaceIteration.actualStageInputs`
  (every stage `t < T`, every demand `k`) from the four groups at every stage and demand
  (`atStages`), and the consumer `actual_continuation_iteration` applied to it. For a fixed datum
  these hypotheses cannot all hold: the horizon condition of `gridGuards` and the cutoff condition
  of `nearRows` bound the demand. The statements on the schedule below are the usable ones;
* `scheduled_inputs_of_schedule`: `ActualScheduleOnSchedule.scheduledStageInputs` from the four
  groups at every stage `t < T` at the demand `horizon D T K (t+1) x` only (`onSchedule`);
* `concrete_continuation`: the observation at the stage `T` at the demand `K` from the four groups
  on the schedule and the observation at the stage zero;
* `concrete_pole_contradiction`: the finite pole argument on the concrete schedule. The guard
  `5(d+1) ≤ P` at the last stage is replaced by `5 ≤ P`.

Not proved here (the complete list of hypotheses of `concrete_pole_contradiction`):

* `density`, on the schedule, and `hs`, `hn` at the stage `T`;
* `germs`, on the schedule; `hC₀`, `initial` at the stage zero; `hC`, `hcan`, `germ` at the stage
  `T`;
* `overlap`, the quadrature chart overlap on the schedule. It is not derived, and it does not
  follow from the other hypotheses. For a grid whose programs ignore the stage the two Taylor
  polynomials have the same coefficients and the statement is false in general: the stage must
  enter through the kernel exponent (`ActualScheduleFamily.stageGrid`). For such a family the
  overlap needs (1) a recentering estimate between the kernel samples of consecutive stages and the
  truncated exponential of half the Taylor argument, where the kernel is the exponential of the
  named logarithm and the Taylor argument is the harmonic approximation of the logarithm, so the
  clocks of the grid must exceed the demand; and (2) a bound for the coefficients of degree
  `d' < j ≤ d` of `F_M` recentred at `1/2`, which are nonnegative and absent from `F'_M`. The cap
  `B` on `|z| ≤ 4` bounds their sum on the inner disk by about `B · 28^-(d'+1)`, and
  `5(d'+1) ≤ k` holds at the stage `t+1`, so this is about `B · 2^(-0.96 k)`, not `2^-(k+2)`.
  The germ overlap and the disk agreement bound each of these coefficients by `2^-(k+1)`, but not
  their sum;
* `guards`, the three conditions of `gridGuards` on the grid, on the schedule;
* `hP`: `5 ≤ P`; `hc`, `witness`: the pole test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualLaplaceFloor (farNode)
open ActualLaplaceIteration (actualStageBody actualStageInputs actual_continuation_iteration)
open ActualLaplaceStep (stepTail)
open ActualScheduleClock
  (capProgram cap_at tail demand degreeProgram degree_guard payment_guard precision_guard final_payment)
open ActualScheduleOnSchedule (scheduledStageInputs scheduled_continuation_iteration scheduled_pole_contradiction)
open ActualScheduleWindow (windowProgram window_guard gridGuards scheduled_far_node)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The groups of stage inputs -/

/-- The density inputs of the stage `t` at the demand `k` of the stage `t+1`. -/
def densityInputs (g : Grid) (Nw : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  sourceReady g (pairT t x) ⋏ nearRows g (inst3 Nw t (ap3 D t k x) x) (pairT t x)

/-- The germ inputs of the stage `t` at the demand `k` of the stage `t+1`. -/
def germInputs (Dg G Bc : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  let p := ap3 D t k x
  let d := inst3 Dg t p x
  let C := inst3 G t p x
  let B := inst3 Bc t p x
  let d' := inst3 Dg (succ t) k x
  let C' := inst3 G (succ t) k x
  (length C ≐ succ d) ⋏ canonicalCoefficients C d (succ d) ⋏ diskCap C (num 4) one B one ⋏
  (length C' ≐ succ d') ⋏ chartOverlap C' C (k+two)

/-- The overlap of the Taylor polynomials of the short window at the stage data `(t+1,x)` and
`(t,x)`, with outward error `2^-(k+2)` on the inner disk about the next centre. -/
def quadratureOverlap (g : Grid) (Nw Dg : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  chartOverlap
    (buffer (weightBody g) (argumentBody g) (inst3 Dg (succ t) k x) (inst3 Nw (succ t) k x) (pairT (succ t) x))
    (buffer (weightBody g) (argumentBody g) (inst3 Dg t (ap3 D t k x) x) (inst3 Nw (succ t) k x) (pairT t x))
    (k+two)

/-- `φ` at every stage `t = var 1` below `T` and every demand `k = var 0`. -/
def atStages (T : PTm n) (φ : Fm PTm (n+1+1)) : Fm PTm n :=
  .all (.all (lt (var 1) (Syn.shift (Syn.shift T)) ⟶ φ))

/-- `φ` at every stage `t = var 0` below `T`. -/
def onSchedule (T : PTm n) (φ : Fm PTm (n+1)) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ φ)

/-! ### One stage -/

/-- The stage inputs of the actual quadrature on the concrete schedule, from the density inputs,
the germ inputs, the quadrature overlap and the guards on the grid. -/
theorem scheduled_stage_body (g : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs g (windowProgram g cap) (demand cap extra) t k x)
    (germs : Γ ⊢[PRAAx] germInputs degreeProgram G (capProgram cap) (demand cap extra) t k x)
    (overlap : Γ ⊢[PRAAx] quadratureOverlap g (windowProgram g cap) degreeProgram (demand cap extra) t k x)
    (guards : Γ ⊢[PRAAx] gridGuards g (num 32*tail cap t k x) t x) :
    Γ ⊢[PRAAx] actualStageBody g (windowProgram g cap) degreeProgram G (capProgram cap) (demand cap extra) t k x := by
  have far : Γ ⊢[PRAAx] farNode g (inst3 (windowProgram g cap) (succ t) k x) (pairT t x)
      (num 32*stepTail (inst3 (capProgram cap) t (ap3 (demand cap extra) t k x) x) (k+two)) := by
    rw [cap_at]
    exact scheduled_far_node g cap t k x density.andE₁ guards
  have g1 := germs.andE₂
  have g2 := g1.andE₂
  have g3 := g2.andE₂
  exact .andI density.andE₁ (.andI density.andE₂ (.andI germs.andE₁ (.andI g1.andE₁ (.andI g2.andE₁
    (.andI g3.andE₁ (.andI g3.andE₂ (.andI overlap (.andI (window_guard g cap extra t k x) (.andI far
      (.andI (degree_guard cap extra t k x) (.andI (payment_guard cap extra t k x)
        (precision_guard cap extra t k x))))))))))))

/-! ### All stages -/

/-- `actualStageInputs` on the concrete schedule, from the four groups at every stage below `T`
and every demand. -/
theorem stage_inputs_of_schedule (g : Grid) (cap : PTm 2) (extra G : PTm 3) (T x : PTm n)
    (density : Γ ⊢[PRAAx] atStages T
      (densityInputs g (windowProgram g cap) (demand cap extra) (var 1) (var 0) (Syn.shift (Syn.shift x))))
    (germs : Γ ⊢[PRAAx] atStages T
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 1) (var 0) (Syn.shift (Syn.shift x))))
    (overlap : Γ ⊢[PRAAx] atStages T
      (quadratureOverlap g (windowProgram g cap) degreeProgram (demand cap extra) (var 1) (var 0)
        (Syn.shift (Syn.shift x))))
    (guards : Γ ⊢[PRAAx] atStages T
      (gridGuards g (num 32*tail cap (var 1) (var 0) (Syn.shift (Syn.shift x))) (var 1) (Syn.shift (Syn.shift x)))) :
    Γ ⊢[PRAAx] actualStageInputs g (windowProgram g cap) degreeProgram G (capProgram cap) (demand cap extra) T x := by
  refine .allI (.allI (.impI ?_))
  exact scheduled_stage_body g cap extra G (var 1) (var 0) _
    ((density.allOpen.allOpen).wk.impE Prf.hyp0) ((germs.allOpen.allOpen).wk.impE Prf.hyp0)
    ((overlap.allOpen.allOpen).wk.impE Prf.hyp0) ((guards.allOpen.allOpen).wk.impE Prf.hyp0)

/-- The consumer `actual_continuation_iteration` on the concrete schedule, with the four groups
required at every stage below `T` and every demand. -/
theorem continuation_all_demands (g : Grid) (cap : PTm 2) (extra G : PTm 3) (T K x : PTm n)
    (density : Γ ⊢[PRAAx] atStages T
      (densityInputs g (windowProgram g cap) (demand cap extra) (var 1) (var 0) (Syn.shift (Syn.shift x))))
    (germs : Γ ⊢[PRAAx] atStages T
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 1) (var 0) (Syn.shift (Syn.shift x))))
    (overlap : Γ ⊢[PRAAx] atStages T
      (quadratureOverlap g (windowProgram g cap) degreeProgram (demand cap extra) (var 1) (var 0)
        (Syn.shift (Syn.shift x))))
    (guards : Γ ⊢[PRAAx] atStages T
      (gridGuards g (num 32*tail cap (var 1) (var 0) (Syn.shift (Syn.shift x))) (var 1) (Syn.shift (Syn.shift x))))
    (base : Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G zero
      (horizon (demand cap extra) T K zero x) x) :
    Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G T K x :=
  actual_continuation_iteration g (windowProgram g cap) degreeProgram G (capProgram cap) (demand cap extra) T K x
    (stage_inputs_of_schedule g cap extra G T x density germs overlap guards) base

/-- `scheduledStageInputs` on the concrete schedule, from the four groups at every stage `t < T`
at the demand `horizon D T K (t+1) x`. -/
theorem scheduled_inputs_of_schedule (g : Grid) (cap : PTm 2) (extra G : PTm 3) (T K x : PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (overlap : Γ ⊢[PRAAx] onSchedule T
      (quadratureOverlap g (windowProgram g cap) degreeProgram (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g
        (num 32*tail cap (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] scheduledStageInputs g (windowProgram g cap) degreeProgram G (capProgram cap) (demand cap extra)
      T K x := by
  refine .allI (.impI ?_)
  exact scheduled_stage_body g cap extra G (var 0) _ _
    (density.allOpen.wk.impE Prf.hyp0) (germs.allOpen.wk.impE Prf.hyp0)
    (overlap.allOpen.wk.impE Prf.hyp0) (guards.allOpen.wk.impE Prf.hyp0)

/-! ### The continuation and the contradiction on the concrete schedule -/

/-- The continuation on the concrete schedule: from the four groups of stage inputs on the
schedule and the observation at the stage zero at the backward-computed demand, the observation at
the stage `T` at the demand `K`. -/
theorem concrete_continuation (g : Grid) (cap : PTm 2) (extra G : PTm 3) (T K x : PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (overlap : Γ ⊢[PRAAx] onSchedule T
      (quadratureOverlap g (windowProgram g cap) degreeProgram (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g
        (num 32*tail cap (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (var 0) (Syn.shift x)))
    (base : Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G zero
      (horizon (demand cap extra) T K zero x) x) :
    Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G T K x :=
  scheduled_continuation_iteration g (windowProgram g cap) degreeProgram G (capProgram cap) (demand cap extra) T K x
    (scheduled_inputs_of_schedule g cap extra G T K x density germs overlap guards) base

/-- The finite pole argument on the concrete schedule. With `Nw = windowProgram g cap`,
`Dg = degreeProgram`, `D = demand cap extra` and `p₀ = horizon D T P 0 x`: the four groups of
stage inputs on the schedule, the initial agreement at the stage zero, the density inputs and the
germ at the stage `T`, a final demand `P ≥ 5` and a certified lower bound `2(B+1)+1` for one
phase-modulated quadrature of the window of the stage `T` derive every formula. -/
theorem concrete_pole_contradiction (g : Grid) (phase cap : PTm 2) (extra G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (overlap : Γ ⊢[PRAAx] onSchedule T
      (quadratureOverlap g (windowProgram g cap) degreeProgram (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g
        (num 32*tail cap (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (var 0) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram g cap) zero (horizon (demand cap extra) T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x) (horizon (demand cap extra) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows g (inst3 (windowProgram g cap) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram g cap) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody g) (argumentBody g)) (inst3 (windowProgram g cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  scheduled_pole_contradiction g phase (windowProgram g cap) degreeProgram G (capProgram cap) (demand cap extra)
    T P x B φ (scheduled_inputs_of_schedule g cap extra G T P x density germs overlap guards) hC₀ initial hs hn hC
    hcan germ (final_payment T P x hP) hc witness

#print axioms scheduled_stage_body
#print axioms stage_inputs_of_schedule
#print axioms concrete_continuation
#print axioms concrete_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleAssembly
