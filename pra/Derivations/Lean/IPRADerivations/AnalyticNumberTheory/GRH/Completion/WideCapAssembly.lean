import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapOverlap

/-!
# The finite pole argument on the concrete schedule without the quadrature overlap hypothesis

`ActualScheduleAssembly.concrete_pole_contradiction` takes the quadrature chart overlap of
consecutive stages (`quadratureOverlap`) as a hypothesis on the schedule. `WideCapOverlap` derives
it at a stage `t` from the coefficient table of the stage `t` (the observation that the iteration
carries), the germ cap on `|z| ≤ 32`, the truncation guard and the recentring. Since the
observation is available only inside the step of the iteration, the stage inputs are required here
only where the observation of their stage holds:

* `observedStageInputs`: at every stage `t < T` of the backward schedule, the observation of the
  stage `t` at its demand implies `ActualLaplaceIteration.actualStageBody`;
* `observed_continuation_iteration`, `observed_pole_contradiction`: the statements of
  `ActualScheduleOnSchedule.scheduled_continuation_iteration` and `scheduled_pole_contradiction`
  from `observedStageInputs` (the proof of the backward transfer uses the stage inputs only
  together with that observation);
* `wideGermInputs`: the germ inputs of `ActualScheduleAssembly.germInputs` with the cap of the germ
  of the stage `t` on the disk `|z| ≤ 32` (it gives the pilot's cap on `|z| ≤ 4`, `germ_inputs`);
* `wide_pole_contradiction`: `concrete_pole_contradiction` with `germs` replaced by the wide germ
  inputs on the schedule and `overlap` replaced by the truncation guard and the recentring on the
  schedule.

Not proved here (the complete list of hypotheses of `wide_pole_contradiction`): on the schedule,
`density`, `germs` (wide), `guards` (the grid guards), `truncation`
(`WideCapOverlap.truncationGuard`) and `recentring` (`WideCapOverlap.chartRecentring`, the kernel
recentring together with the exact binomial expansion; see `WideCapOverlap`); `hC₀`, `initial` at the
stage zero; `hs`, `hn`, `hC`, `hcan`, `germ` at the stage `T`; `hP : 5 ≤ P`; the pole test `hc`,
`witness`. Compared with `concrete_pole_contradiction`, the hypothesis `overlap` is gone.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapAssembly

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon observation)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualLaplaceFloor (near_prefix)
open ActualLaplaceIteration (actualStageBody excess stage_body five_payment)
open ActualLaplacePole (base_of_disk)
open ActualLaplaceStep (actual_witness_contradiction)
open ActualScheduleAssembly (densityInputs germInputs onSchedule scheduled_stage_body)
open ActualScheduleClock (capProgram cap_at demand degreeProgram final_payment)
open ActualScheduleOnSchedule (scheduleStep transfer_on_schedule)
open ActualScheduleWindow (windowProgram gridGuards)
open ActualScheduleClock (tail)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (obsCode obs_correct rows_window_congr stageObservation stage_step)
open FinitePolePilotTransfer (coefficientRows chartOverlap disk_of_coefficients)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open WideCapCoefficients (pilot_cap)
open WideCapOverlap (chartRecentring truncationGuard concrete_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The iteration with the stage inputs under the observation of their stage -/

/-- At every stage `t < T`, with `k = horizon D T K (t+1) x`: the observation of the stage `t` at
the demand `D(t,k,x)` implies the stage inputs `actualStageBody` of the stage `t`. -/
def observedStageInputs (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    stageObservation (weightBody g) (argumentBody g) Nw Dg G (var 0)
      (ap3 D (var 0) (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
      (Syn.shift x) ⟶
    actualStageBody g Nw Dg G Bc D (var 0)
      (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- The iteration from the stage inputs under the observation of their stage. -/
theorem observed_continuation_iteration (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n)
    (inputs : Γ ⊢[PRAAx] observedStageInputs g Nw Dg G Bc D T K x)
    (base : Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) Nw Dg G zero (horizon D T K zero x) x) :
    Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) Nw Dg G T K x := by
  let f := weightBody g
  let h := argumentBody g
  let A := obsCode f h Nw Dg G
  have step : Γ ⊢[PRAAx] scheduleStep A D T K x := by
    refine .allI (.impI (.impI ?_))
    let X : PTm (n+1) := Syn.shift x
    let k : PTm (n+1) := horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) X
    let p : PTm (n+1) := ap3 D (var 0) k X
    let Δ : List (Fm PTm (n+1)) := observation A (var 0) p X :: lt (var 0) (Syn.shift T) :: Γ.map Fm.shift
    have held : Δ ⊢[PRAAx] observation A (var 0) p X := Prf.hyp0
    have obs := (obs_correct f h Nw Dg G (var 0) p X).iffMp held
    have body : Δ ⊢[PRAAx] actualStageBody g Nw Dg G Bc D (var 0) k X :=
      (inputs.allOpen.wk.wk.impE Prf.hyp1).impE obs
    have inp := stage_body g Nw Dg G Bc D (var 0) k X body
    exact (obs_correct f h Nw Dg G (succ (var 0)) k X).iffMpr
      (stage_step f h Nw Dg G Bc (excess Nw D) D (var 0) k X inp obs)
  exact (obs_correct f h Nw Dg G T K x).iffMp
    (transfer_on_schedule A D T K x ((obs_correct f h Nw Dg G _ _ _).iffMpr base) step)

/-- The finite pole argument from the stage inputs under the observation of their stage. -/
theorem observed_pole_contradiction (g : Grid) (phase : PTm 2) (Nw Dg G Bc : PTm 3) (D : PR 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (inputs : Γ ⊢[PRAAx] observedStageInputs g Nw Dg G Bc D T P x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 Dg zero (horizon D T P zero x) x)
        (inst3 Nw zero (horizon D T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon D T P zero x) x) (horizon D T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows g (inst3 Nw T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 Dg T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 Dg T P x) (succ (inst3 Dg T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hpay : Γ ⊢[PRAAx] le (num 5*succ (inst3 Dg T P x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 Nw T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody g) (argumentBody g)) (inst3 Nw T P x)
        (pairT (succ (inst3 Dg T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  let N := inst3 Nw T P x
  let d := inst3 Dg T P x
  let C := inst3 G T P x
  let y := pairT T x
  have pay := five_payment (succ d) P hpay
  have base := base_of_disk g Nw Dg G (horizon D T P zero x) x hC₀ initial
  have obs : Γ ⊢[PRAAx] coefficientRows (weightBody g) (argumentBody g) N d y C P :=
    observed_continuation_iteration g Nw Dg G Bc D T P x inputs base
  have obs' : Γ ⊢[PRAAx] coefficientRows (weightBody g) (argumentBody g) (N+zero) d y C P :=
    rows_window_congr (weightBody g) (argumentBody g) d y C P (add_zero N).eqSymm obs
  have agreement := disk_of_coefficients (weightBody g) (argumentBody g) (N+zero) d y C P hC pay.andE₁ obs'
  have near : Γ ⊢[PRAAx] nearRows g (N+zero) y :=
    near_prefix g (N+zero) N y (le_congr (add_zero N).eqSymm (.eqRefl _) (le_refl N)) hn
  exact actual_witness_contradiction g phase N zero d y C B (monus P (succ d)) φ hs near hC hcan germ agreement
    pay.andE₂ hc witness

/-! ### The concrete schedule -/

/-- The germ inputs of the stage `t` with the cap of its germ on the disk `|z| ≤ 32`. -/
def wideGermInputs (G : PTm 3) (cap : PTm 2) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  let p := ap3 D t k x
  let d := inst3 degreeProgram t p x
  let C := inst3 G t p x
  let d' := inst3 degreeProgram (succ t) k x
  let C' := inst3 G (succ t) k x
  (length C ≐ succ d) ⋏ canonicalCoefficients C d (succ d) ⋏ diskCap C (num 32) one (inst2 cap t x) one ⋏
  (length C' ≐ succ d') ⋏ chartOverlap C' C (k+two)

theorem germ_inputs (G : PTm 3) (cap : PTm 2) (extra : PTm 3) (t k x : PTm n)
    (h : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x) :
    Γ ⊢[PRAAx] germInputs degreeProgram G (capProgram cap) (demand cap extra) t k x := by
  have g1 := h.andE₂
  have g2 := g1.andE₂
  have g3 := g2.andE₂
  have narrow := pilot_cap _ _ g2.andE₁
  simp only [germInputs, cap_at]
  exact .andI h.andE₁ (.andI g1.andE₁ (.andI narrow g3))

/-- The stage inputs of the stage `t` under its observation, on the concrete schedule. -/
theorem wide_stage_body (g : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs g (windowProgram g cap) (demand cap extra) t k x)
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (guards : Γ ⊢[PRAAx] gridGuards g (num 32*tail cap t k x) t x)
    (truncation : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k)
    (recentring : Γ ⊢[PRAAx] chartRecentring (weightBody g) (argumentBody g)
      (inst3 (windowProgram g cap) (succ t) k x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) k)
    (obs : Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G t
      (ap3 (demand cap extra) t k x) x) :
    Γ ⊢[PRAAx] actualStageBody g (windowProgram g cap) degreeProgram G (capProgram cap) (demand cap extra) t k x :=
  scheduled_stage_body g cap extra G t k x density (germ_inputs G cap extra t k x germs)
    (concrete_overlap g cap extra G t k x density germs.andE₁ germs.andE₂.andE₁ germs.andE₂.andE₂.andE₁ obs
      truncation recentring)
    guards

/-- The finite pole argument on the concrete schedule, with the quadrature overlap derived. With
`Nw = windowProgram g cap`, `Dg = degreeProgram`, `D = demand cap extra`, `k_t = horizon D T P (t+1) x`:
the density inputs, the wide germ inputs, the grid guards, the truncation guard and the recentring
at every stage `t < T` of the schedule, the initial agreement at the stage zero, the density inputs
and the germ at the stage `T`, a final demand `P ≥ 5` and a certified lower bound `2(B+1)+1` for
one phase-modulated quadrature of the window of the stage `T` derive every formula. -/
theorem wide_pole_contradiction (g : Grid) (phase cap : PTm 2) (extra G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G cap (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g
        (num 32*tail cap (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (var 0) (Syn.shift x)))
    (truncation : Γ ⊢[PRAAx] onSchedule T
      (truncationGuard
        (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x))
        (inst3 degreeProgram (succ (var 0))
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst2 cap (var 0) (Syn.shift x))
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
    (recentring : Γ ⊢[PRAAx] onSchedule T
      (chartRecentring (weightBody g) (argumentBody g)
        (inst3 (windowProgram g cap) (succ (var 0))
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x))
        (inst3 degreeProgram (succ (var 0))
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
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
    Γ ⊢[PRAAx] φ := by
  have inputs : Γ ⊢[PRAAx] observedStageInputs g (windowProgram g cap) degreeProgram G (capProgram cap)
      (demand cap extra) T P x := by
    refine .allI (.impI (.impI ?_))
    exact wide_stage_body g cap extra G (var 0) _ _
      (density.allOpen.wk.wk.impE Prf.hyp1) (germs.allOpen.wk.wk.impE Prf.hyp1)
      (guards.allOpen.wk.wk.impE Prf.hyp1) (truncation.allOpen.wk.wk.impE Prf.hyp1)
      (recentring.allOpen.wk.wk.impE Prf.hyp1) Prf.hyp0
  exact observed_pole_contradiction g phase (windowProgram g cap) degreeProgram G (capProgram cap) (demand cap extra)
    T P x B φ inputs hC₀ initial hs hn hC hcan germ (final_payment T P x hP) hc witness

#print axioms observed_continuation_iteration
#print axioms wide_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapAssembly
