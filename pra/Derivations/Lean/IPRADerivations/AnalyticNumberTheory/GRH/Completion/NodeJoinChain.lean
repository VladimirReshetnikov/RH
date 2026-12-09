import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeSourceChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinMoments

/-!
# The concrete schedule and the moment caps for a weight read through positivity only

`NormalisedJoinSchedule` and `NormalisedJoinMoments` build the pole argument on the slack schedule
for the normalised split weights `normWeight ν gd gk`; they read the density grid `gd` only to derive,
at every stage `t`, the positivity of the weights on the window of the stage
(`NormalisedJoinStep.norm_positive`). `NodeSourceChain` restates the pilot with that positivity as
the stage input (`posStageBody`, `pos_observed_pole_contradiction`). This module restates the two
layers above it for an arbitrary weight program `f` and the arguments of a kernel grid `gk`, with
the positivity on the schedule as an input:

* `stagePositive f gk Nw D t k x`: positivity of `f` and of the arguments of `gk` on the window
  `N_t = Nw(t, D(t,k,x), x)` of the stage `t` at the datum `(t, x)`;
* `pos_scheduled_stage_body`, `pos_concrete_overlap`, `pos_wide_stage_body`,
  `pos_observed_wide_pole_contradiction`: the copies of `NormalisedJoinSchedule`;
* `pos_stage_moment_caps`, `pos_stage_recentring`, `pos_slack_observed_pole_contradiction`,
  `pos_taylor_observed_pole_contradiction`: the copies of `NormalisedJoinMoments`.

The demands, windows, degrees and precisions are those of the normalised chain verbatim: they read
neither the weights nor a density grid.

Not proved here: the displayed hypotheses of each theorem (those of the normalised copies with the
density inputs replaced by the positivity on the schedule).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinChain

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualScheduleAssembly (germInputs onSchedule)
open ActualScheduleClock (capProgram cap_at tail halfDegree demand degreeProgram degree_guard payment_guard
  precision_guard final_payment)
open ActualScheduleWindow (windowProgram window_guard gridGuards scheduled_far_node)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTransfer (chartOverlap)
open FinitePolePilotTail (positive_terms_mono)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open SignedGammaWindowSelection.Grid (scalarAt)
open WideCapOverlap (chartRecentring truncationGuard stage_overlap schedule_orders)
open WideCapAssembly (wideGermInputs germ_inputs)
open WideCapCoefficients (high_caps disk_circle)
open ChartRecentringHead (recentring_of_kernel)
open ChartRecentringAssembly (degree_order)
open ChartRecentringCoefficients (kernel_of_coefficients)
open ChartRecentringGuard (constantCap capAt constant_cap_at lengthSum)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree momentCaps coefficients_of_nodes)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackScheduleGuard (slack_truncation_on_schedule)
open MomentCapsStage (caps_of_high)
open MomentCapsPole (capRoom subst_capRoom)
open NodeSourceChain (posStageBody posObservedInputs pos_observed_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- **The positivity of one stage**: `f` and the arguments of `gk` are nonnegative reals on the
window `N_t = Nw(t, D(t,k,x), x)` at the datum `(t, x)`. -/
def stagePositive (f : PTm 2) (gk : Grid) (Nw : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  positiveTerms f (inst3 Nw t (ap3 D t k x) x) (pairT t x) ⋏
    positiveTerms (argumentBody gk) (inst3 Nw t (ap3 D t k x) x) (pairT t x)

/-! ### One stage of the concrete schedule -/

/-- The stage inputs on the concrete schedule from the positivity of the stage, the source of `gk`,
the germ inputs, the overlap and the guards of `gk`. -/
theorem pos_scheduled_stage_body (f : PTm 2) (gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (positive : Γ ⊢[PRAAx] stagePositive f gk (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (germs : Γ ⊢[PRAAx] germInputs degreeProgram G (capProgram cap) (demand cap extra) t k x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (buffer f (argumentBody gk) (inst3 degreeProgram (succ t) k x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT (succ t) x))
      (buffer f (argumentBody gk) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT t x))
      (k+two))
    (guards : Γ ⊢[PRAAx] gridGuards gk (num 32*tail cap t k x) t x) :
    Γ ⊢[PRAAx] posStageBody f gk (windowProgram gk cap) degreeProgram G (capProgram cap) (demand cap extra)
      t k x := by
  unfold germInputs at germs
  have g0 := germs.andE₁
  have g1 := germs.andE₂.andE₁
  have g2 := germs.andE₂.andE₂.andE₁
  have g3 := germs.andE₂.andE₂.andE₂.andE₁
  have g4 := germs.andE₂.andE₂.andE₂.andE₂
  exact .andI positive.andE₁ (.andI positive.andE₂ (.andI ready (.andI g0 (.andI g1
    (.andI g2 (.andI g3 (.andI g4 (.andI overlap (.andI (window_guard gk cap extra t k x)
      (.andI (by rw [cap_at]; exact scheduled_far_node gk cap t k x ready guards)
        (.andI (degree_guard cap extra t k x) (.andI (payment_guard cap extra t k x)
          (precision_guard cap extra t k x)))))))))))))

/-- The overlap of consecutive stages on the concrete schedule. -/
theorem pos_concrete_overlap (f : PTm 2) (gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (positive : Γ ⊢[PRAAx] stagePositive f gk (windowProgram gk cap) (demand cap extra) t k x)
    (hC : Γ ⊢[PRAAx] length (inst3 G t (ap3 (demand cap extra) t k x) x) ≐
      succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)))
    (wide : Γ ⊢[PRAAx] diskCap (inst3 G t (ap3 (demand cap extra) t k x) x) (num 32) one (inst2 cap t x) one)
    (obs : Γ ⊢[PRAAx] stageObservation f (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x)
    (guard : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k)
    (rec : Γ ⊢[PRAAx] chartRecentring f (argumentBody gk)
      (inst3 (windowProgram gk cap) (succ t) k x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) k) :
    Γ ⊢[PRAAx] chartOverlap
      (buffer f (argumentBody gk) (inst3 degreeProgram (succ t) k x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT (succ t) x))
      (buffer f (argumentBody gk) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT t x))
      (k+two) := by
  have orders := schedule_orders (Γ := Γ) cap extra t k x
  exact stage_overlap f (argumentBody gk) _ _ _ _ (halfDegree cap extra t k x) _ _ _ _ _ k
    (window_guard gk cap extra t k x) positive.andE₁ positive.andE₂ hC hcan wide obs orders.andE₁
    orders.andE₂.andE₁ orders.andE₂.andE₂.andE₁ orders.andE₂.andE₂.andE₂ guard rec

/-- The stage inputs of the stage `t` under its observation, on the concrete schedule. -/
theorem pos_wide_stage_body (f : PTm 2) (gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (positive : Γ ⊢[PRAAx] stagePositive f gk (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (guards : Γ ⊢[PRAAx] gridGuards gk (num 32*tail cap t k x) t x)
    (truncation : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k)
    (recentring : Γ ⊢[PRAAx] chartRecentring f (argumentBody gk)
      (inst3 (windowProgram gk cap) (succ t) k x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) k)
    (obs : Γ ⊢[PRAAx] stageObservation f (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x) :
    Γ ⊢[PRAAx] posStageBody f gk (windowProgram gk cap) degreeProgram G (capProgram cap) (demand cap extra)
      t k x :=
  pos_scheduled_stage_body f gk cap extra G t k x positive ready (germ_inputs G cap extra t k x germs)
    (pos_concrete_overlap f gk cap extra G t k x positive germs.andE₁ germs.andE₂.andE₁
      germs.andE₂.andE₂.andE₁ obs truncation recentring)
    guards

/-- **The finite pole argument on the concrete schedule** for a weight read through positivity
only, with the recentring of every stage required only under the observation of that stage. -/
theorem pos_observed_wide_pole_contradiction (f : PTm 2) (gk : Grid) (phase cap : PTm 2) (extra G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (positive : Γ ⊢[PRAAx] onSchedule T
      (stagePositive f gk (windowProgram gk cap) (demand cap extra) (var 0)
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
      (stageObservation f (argumentBody gk) (windowProgram gk cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0)
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        chartRecentring f (argumentBody gk)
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
      (buffer f (argumentBody gk) (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram gk cap) zero (horizon (demand cap extra) T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x) (horizon (demand cap extra) T P zero x))
    (positiveT : Γ ⊢[PRAAx] positiveTerms f (inst3 (windowProgram gk cap) T P x) (pairT T x) ⋏
      positiveTerms (argumentBody gk) (inst3 (windowProgram gk cap) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram gk cap) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase f (argumentBody gk)) (inst3 (windowProgram gk cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  refine pos_observed_pole_contradiction f gk phase (windowProgram gk cap) degreeProgram G (capProgram cap)
    (demand cap extra) T P x B φ ?_ hC₀ initial positiveT hC hcan germ (final_payment T P x hP) hc witness
  unfold posObservedInputs
  refine .allI (.impI (.impI ?_))
  exact pos_wide_stage_body f gk cap extra G (var 0) _ (Syn.shift x)
    (positive.allOpen.wk.wk.impE Prf.hyp1) (ready.allOpen.wk.wk.impE Prf.hyp1)
    (germs.allOpen.wk.wk.impE Prf.hyp1) (guards.allOpen.wk.wk.impE Prf.hyp1)
    (truncation.allOpen.wk.wk.impE Prf.hyp1) ((recentring.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0) Prf.hyp0

/-! ### The moment caps -/

/-- The moment caps of the window of the stage `t+1` at the datum `(t,x)`. -/
theorem pos_stage_moment_caps (f : PTm 2) (gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x L : PTm n)
    (positive : Γ ⊢[PRAAx] stagePositive f gk (windowProgram gk cap) (demand cap extra) t k x)
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (room : Γ ⊢[PRAAx] le (succ (inst2 cap t x)) (unit L))
    (obs : Γ ⊢[PRAAx] stageObservation f (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x) :
    Γ ⊢[PRAAx] momentCaps f (argumentBody gk) (inst3 (windowProgram gk cap) (succ t) k x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) L :=
  caps_of_high _ _ _ _ _ _ _ _
    (high_caps f (argumentBody gk) (inst3 (windowProgram gk cap) (succ t) k x) _ _
      (pairT t x) _ (inst2 cap t x) _ (window_guard gk cap extra t k x) positive.andE₁ positive.andE₂ germs.andE₁
      germs.andE₂.andE₁ (disk_circle _ _ _ germs.andE₂.andE₂.andE₁) obs
      (schedule_orders (Γ := Γ) cap extra t k x).andE₂.andE₂.andE₁)
    (degree_order cap extra t k x) room

/-- The recentring of the stage `t` from the per-node kernel recentring. -/
theorem pos_stage_recentring (f : PTm 2) (gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x L : PTm n)
    (positive : Γ ⊢[PRAAx] stagePositive f gk (windowProgram gk cap) (demand cap extra) t k x)
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (room : Γ ⊢[PRAAx] le (succ (inst2 cap t x)) (unit L))
    (obs : Γ ⊢[PRAAx] stageObservation f (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x)
    (agree : Γ ⊢[PRAAx] argumentsAgree (argumentBody gk) (inst3 (windowProgram gk cap) (succ t) k x)
      (pairT t x) (pairT (succ t) x))
    (nodes : Γ ⊢[PRAAx] nodeKernelRecentring f (argumentBody gk)
      (inst3 (windowProgram gk cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x) (succ (k+two)+succ (inst3 degreeProgram (succ t) k x)+L)) :
    Γ ⊢[PRAAx] chartRecentring f (argumentBody gk) (inst3 (windowProgram gk cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x) k := by
  have hMN := window_guard (Γ := Γ) gk cap extra t k x
  exact recentring_of_kernel _ _ _ _ _ _ _ _ (degree_order cap extra t k x)
    (kernel_of_coefficients _ _ _ _ _ _ _ _
      (coefficients_of_nodes _ _ _ _ _ _ _ _ L (positive_terms_mono _ _ _ _ hMN positive.andE₁)
        (positive_terms_mono _ _ _ _ hMN positive.andE₂) agree
        (pos_stage_moment_caps f gk cap extra G t k x L positive germs room obs) nodes))

/-- The pole argument on the slack schedule for a weight read through positivity only, with the
moment caps derived and the per-node kernel recentring under the observation. -/
theorem pos_slack_observed_pole_contradiction (f : PTm 2) (gk : Grid) (phase cap : PTm 2) (extra G : PTm 3)
    (T P x B L : PTm n) (φ : Fm PTm n)
    (positive : Γ ⊢[PRAAx] onSchedule T
      (stagePositive f gk (windowProgram gk cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (ready : Γ ⊢[PRAAx] onSchedule T (sourceReady gk (pairT (var 0) (Syn.shift x))))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G cap (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards gk (num 32*tail cap (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (truncation : Γ ⊢[PRAAx] onSchedule T
      (truncationGuard
        (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst2 cap (var 0) (Syn.shift x))
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (stageObservation f (argumentBody gk) (windowProgram gk cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        nodeKernelRecentring f (argumentBody gk)
          (inst3 (windowProgram gk cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (succ ((horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift L)))
    (agree : Γ ⊢[PRAAx] onSchedule T
      (argumentsAgree (argumentBody gk)
        (inst3 (windowProgram gk cap) (succ (var 0)) (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))))
    (room : Γ ⊢[PRAAx] onSchedule T (le (succ (inst2 cap (var 0) (Syn.shift x))) (unit (Syn.shift L))))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk)
        (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram gk cap) zero (horizon (demand cap extra) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x)
      (horizon (demand cap extra) T P zero x))
    (positiveT : Γ ⊢[PRAAx] positiveTerms f (inst3 (windowProgram gk cap) T P x) (pairT T x) ⋏
      positiveTerms (argumentBody gk) (inst3 (windowProgram gk cap) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram gk cap) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase f (argumentBody gk)) (inst3 (windowProgram gk cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  refine pos_observed_wide_pole_contradiction f gk phase cap extra G T P x B φ positive ready germs guards
    truncation ?_ hC₀ initial positiveT hC hcan germ hP hc witness
  unfold onSchedule
  refine .allI (.impI (.impI ?_))
  exact pos_stage_recentring f gk cap extra G (var 0) _ (Syn.shift x) (Syn.shift L)
    (positive.allOpen.wk.wk.impE Prf.hyp1) (germs.allOpen.wk.wk.impE Prf.hyp1)
    (room.allOpen.wk.wk.impE Prf.hyp1) Prf.hyp0 (agree.allOpen.wk.wk.impE Prf.hyp1)
    ((nodes.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)

/-- **The pole argument on the schedule with the constant cap `c(x)` and the Taylor slack**, for a
weight read through positivity only. -/
theorem pos_taylor_observed_pole_contradiction (f : PTm 2) (gk : Grid) (phase : PTm 2) (c ℓ : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (positive : Γ ⊢[PRAAx] onSchedule T
      (stagePositive f gk (windowProgram gk (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (ready : Γ ⊢[PRAAx] onSchedule T (sourceReady gk (pairT (var 0) (Syn.shift x))))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards gk (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (stageObservation f (argumentBody gk) (windowProgram gk (constantCap c)) degreeProgram G (var 0)
          (ap3 (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        nodeKernelRecentring f (argumentBody gk)
          (inst3 (windowProgram gk (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (succ ((horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift (capAt ℓ x))))
    (agree : Γ ⊢[PRAAx] onSchedule T
      (argumentsAgree (argumentBody gk)
        (inst3 (windowProgram gk (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))))
    (room : Γ ⊢[PRAAx] capRoom c ℓ x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk)
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x)
        (inst3 (windowProgram gk (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) gk ℓ)) T P zero x))
    (positiveT : Γ ⊢[PRAAx] positiveTerms f (inst3 (windowProgram gk (constantCap c)) T P x) (pairT T x) ⋏
      positiveTerms (argumentBody gk) (inst3 (windowProgram gk (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset gk ℓ x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram gk (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase f (argumentBody gk)) (inst3 (windowProgram gk (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  refine pos_slack_observed_pole_contradiction f gk phase (constantCap c) (taylorSlack (constantCap c) gk ℓ) G T P x B
    (capAt ℓ x) φ positive ready germs guards (slack_truncation_on_schedule c gk ℓ T P x final) nodes agree ?_ hC₀
    initial positiveT hC hcan germ
    (le_trans (by ipra_le 255+20*𝔞 (lengthSum (capAt c x))+5*𝔞 (slackOffset gk ℓ x)) final) hc witness
  unfold onSchedule
  ipra_enter [hlt] with [room] using [subst_capRoom]
  rw [constant_cap_at]
  exact room

#print axioms pos_scheduled_stage_body
#print axioms pos_concrete_overlap
#print axioms pos_wide_stage_body
#print axioms pos_observed_wide_pole_contradiction
#print axioms pos_stage_moment_caps
#print axioms pos_stage_recentring
#print axioms pos_slack_observed_pole_contradiction
#print axioms pos_taylor_observed_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinChain
