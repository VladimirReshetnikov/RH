import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitChainStep

/-!
# The concrete schedule for a split quadrature

Notation of `SplitChainStep`: the density grid `gd`, the kernel grid `gk`, the split weights
`w = splitWeightBody gd gk` and the arguments `a = argumentBody gk`. The window of the schedule is the
window program of the kernel grid, `Nw = windowProgram gk cap`: the windows are cut by the arguments,
which are those of `gk`. The demand is `D = demand cap extra`, `k` the demand of the stage `t+1`,
`p = D(t,k,x)`, `d`, `d'` the degrees of the stages `t`, `t+1`.

Proved here, as object derivations for free terms (the copies of `ActualScheduleAssembly`,
`WideCapOverlap` and `WideCapAssembly` for a pair of grids):

* `split_scheduled_stage_body`: `SplitChainStep.splitStageBody` on the concrete schedule from the
  density inputs `densityInputs gd (windowProgram gk cap) D t k x` (source and near rows of the
  DENSITY grid on the window of the KERNEL grid), the source `sourceReady gk (t,x)` of the kernel
  grid, the germ inputs, the overlap of the split quadrature and the grid guards `gridGuards gk`;
* `split_concrete_overlap`: the overlap of the split quadrature of consecutive stages from the same
  density inputs and source, the germ inputs with the wide cap, the observation of the stage `t`, the
  truncation guard and the recentring (`WideCapOverlap.concrete_overlap`);
* `split_wide_stage_body`: the two combined (`WideCapAssembly.wide_stage_body`);
* `split_observed_wide_pole_contradiction`: the finite pole argument on the concrete schedule of the
  split quadrature with the recentring of every stage required only under the observation of that
  stage (`MomentCapsStage.observed_wide_pole_contradiction`).

Not proved here (hypotheses of `split_observed_wide_pole_contradiction`): on the schedule, `density`
(of `gd` on the windows of `gk`), `ready` (`sourceReady gk (t,x)`), `germs` (wide), `guards`
(`gridGuards gk`), `truncation`, `recentring` (under the observation); `hC₀`, `initial` at the stage
zero; `hs`, `hn` (of `gd`), `hv` (`1 ≤ v'(gk)`), `hC`, `hcan`, `germ` at the stage `T`; `hP : 5 ≤ P`;
the pole test `hc`, `witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainSchedule

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualLaplaceFloor (farNode)
open ActualLaplaceStep (stepTail)
open ActualScheduleAssembly (densityInputs germInputs onSchedule)
open ActualScheduleClock (capProgram cap_at tail halfDegree demand degreeProgram degree_guard payment_guard
  precision_guard final_payment)
open ActualScheduleWindow (windowProgram window_guard gridGuards scheduled_far_node)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTransfer (chartOverlap)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open SignedGammaWindowSelection.Grid (scalarAt)
open WideCapOverlap (chartRecentring truncationGuard stage_overlap schedule_orders)
open WideCapAssembly (wideGermInputs germ_inputs)
open AnchoredChainGrid (splitWeightBody)
open SplitChainStep (split_positive splitStageBody splitObservedInputs split_observed_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One stage -/

/-- The split stage inputs on the concrete schedule from the density inputs of `gd` on the windows
of `gk`, the source of `gk`, the germ inputs, the overlap and the guards of `gk`. -/
theorem split_scheduled_stage_body (gd gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs gd (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (germs : Γ ⊢[PRAAx] germInputs degreeProgram G (capProgram cap) (demand cap extra) t k x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (buffer (splitWeightBody gd gk) (argumentBody gk) (inst3 degreeProgram (succ t) k x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT (succ t) x))
      (buffer (splitWeightBody gd gk) (argumentBody gk) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT t x))
      (k+two))
    (guards : Γ ⊢[PRAAx] gridGuards gk (num 32*tail cap t k x) t x) :
    Γ ⊢[PRAAx] splitStageBody gd gk (windowProgram gk cap) degreeProgram G (capProgram cap) (demand cap extra)
      t k x := by
  have far : Γ ⊢[PRAAx] farNode gk (inst3 (windowProgram gk cap) (succ t) k x) (pairT t x)
      (num 32*stepTail (inst3 (capProgram cap) t (ap3 (demand cap extra) t k x) x) (k+two)) := by
    rw [cap_at]
    exact scheduled_far_node gk cap t k x ready guards
  have g1 := germs.andE₂
  have g2 := g1.andE₂
  have g3 := g2.andE₂
  exact .andI density.andE₁ (.andI ready (.andI density.andE₂ (.andI germs.andE₁ (.andI g1.andE₁
    (.andI g2.andE₁ (.andI g3.andE₁ (.andI g3.andE₂ (.andI overlap (.andI (window_guard gk cap extra t k x)
      (.andI far (.andI (degree_guard cap extra t k x) (.andI (payment_guard cap extra t k x)
        (precision_guard cap extra t k x)))))))))))))

/-- The overlap of the split quadrature of the stages `t` and `t+1` on the concrete schedule. -/
theorem split_concrete_overlap (gd gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs gd (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (hC : Γ ⊢[PRAAx] length (inst3 G t (ap3 (demand cap extra) t k x) x) ≐
      succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)))
    (wide : Γ ⊢[PRAAx] diskCap (inst3 G t (ap3 (demand cap extra) t k x) x) (num 32) one (inst2 cap t x) one)
    (obs : Γ ⊢[PRAAx] stageObservation (splitWeightBody gd gk) (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x)
    (guard : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k)
    (rec : Γ ⊢[PRAAx] chartRecentring (splitWeightBody gd gk) (argumentBody gk)
      (inst3 (windowProgram gk cap) (succ t) k x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) k) :
    Γ ⊢[PRAAx] chartOverlap
      (buffer (splitWeightBody gd gk) (argumentBody gk) (inst3 degreeProgram (succ t) k x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT (succ t) x))
      (buffer (splitWeightBody gd gk) (argumentBody gk) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT t x))
      (k+two) := by
  have positive := split_positive gd gk _ (pairT t x) density.andE₁ ready density.andE₂
  have orders := schedule_orders (Γ := Γ) cap extra t k x
  exact stage_overlap (splitWeightBody gd gk) (argumentBody gk) _ _ _ _ (halfDegree cap extra t k x) _ _ _ _ _ k
    (window_guard gk cap extra t k x) positive.andE₁ positive.andE₂ hC hcan wide obs orders.andE₁
    orders.andE₂.andE₁ orders.andE₂.andE₂.andE₁ orders.andE₂.andE₂.andE₂ guard rec

/-- The split stage inputs of the stage `t` under its observation, on the concrete schedule. -/
theorem split_wide_stage_body (gd gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs gd (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (guards : Γ ⊢[PRAAx] gridGuards gk (num 32*tail cap t k x) t x)
    (truncation : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k)
    (recentring : Γ ⊢[PRAAx] chartRecentring (splitWeightBody gd gk) (argumentBody gk)
      (inst3 (windowProgram gk cap) (succ t) k x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) k)
    (obs : Γ ⊢[PRAAx] stageObservation (splitWeightBody gd gk) (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x) :
    Γ ⊢[PRAAx] splitStageBody gd gk (windowProgram gk cap) degreeProgram G (capProgram cap) (demand cap extra)
      t k x :=
  split_scheduled_stage_body gd gk cap extra G t k x density ready (germ_inputs G cap extra t k x germs)
    (split_concrete_overlap gd gk cap extra G t k x density ready germs.andE₁ germs.andE₂.andE₁
      germs.andE₂.andE₂.andE₁ obs truncation recentring)
    guards

/-! ### The iteration on the concrete schedule -/

/-- The finite pole argument on the concrete schedule of the split quadrature, with the recentring
of every stage `t < T` required only under the observation of the stage `t` at its demand. -/
theorem split_observed_wide_pole_contradiction (gd gk : Grid) (phase cap : PTm 2) (extra G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs gd (windowProgram gk cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (ready : Γ ⊢[PRAAx] onSchedule T (sourceReady gk (pairT (var 0) (Syn.shift x))))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G cap (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards gk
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
      (stageObservation (splitWeightBody gd gk) (argumentBody gk) (windowProgram gk cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0)
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        chartRecentring (splitWeightBody gd gk) (argumentBody gk)
          (inst3 (windowProgram gk cap) (succ (var 0))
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
      (buffer (splitWeightBody gd gk) (argumentBody gk) (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram gk cap) zero (horizon (demand cap extra) T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x) (horizon (demand cap extra) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady gd (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows gd (inst3 (windowProgram gk cap) T P x) (pairT T x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator (pairT T x)))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram gk cap) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (splitWeightBody gd gk) (argumentBody gk)) (inst3 (windowProgram gk cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have inputs : Γ ⊢[PRAAx] splitObservedInputs gd gk (windowProgram gk cap) degreeProgram G (capProgram cap)
      (demand cap extra) T P x := by
    refine .allI (.impI (.impI ?_))
    exact split_wide_stage_body gd gk cap extra G (var 0) _ _
      (density.allOpen.wk.wk.impE Prf.hyp1) (ready.allOpen.wk.wk.impE Prf.hyp1)
      (germs.allOpen.wk.wk.impE Prf.hyp1) (guards.allOpen.wk.wk.impE Prf.hyp1)
      (truncation.allOpen.wk.wk.impE Prf.hyp1) ((recentring.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0) Prf.hyp0
  exact split_observed_pole_contradiction gd gk phase (windowProgram gk cap) degreeProgram G (capProgram cap)
    (demand cap extra) T P x B φ inputs hC₀ initial hs hn hv hC hcan germ (final_payment T P x hP) hc witness

#print axioms split_scheduled_stage_body
#print axioms split_concrete_overlap
#print axioms split_wide_stage_body
#print axioms split_observed_wide_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainSchedule
