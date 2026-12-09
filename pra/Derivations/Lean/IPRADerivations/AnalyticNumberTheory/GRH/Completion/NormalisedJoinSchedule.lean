import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitChainSchedule

/-!
# The concrete schedule for the normalised split quadrature

Notation of `NormalisedJoinStep`: density grid `gd`, kernel grid `gk`, normalised weights
`normWeight ν gd gk = scaledBody ν (splitWeightBody gd gk)` (the split weights times `2^(-ν(x))` at
the packed datum `(t, x)`), arguments `argumentBody gk`, windows `windowProgram gk cap` (cut by the
arguments, so the same windows as for the unnormalised quadrature), demand `D = demand cap extra`.

Proved here, as object derivations for free terms (the copies of the theorems of
`SplitChainSchedule` for the normalised weights; the proofs differ only in reading positivity through
`NormalisedJoinStep.norm_positive`):

* `norm_scheduled_stage_body`: `normStageBody` on the concrete schedule;
* `norm_concrete_overlap`: the overlap of the normalised quadrature of consecutive stages;
* `norm_wide_stage_body`: the two combined;
* `norm_observed_wide_pole_contradiction`: the finite pole argument on the concrete schedule with
  the recentring of every stage required only under the observation of that stage.

Not proved here (hypotheses of `norm_observed_wide_pole_contradiction`): those of
`SplitChainSchedule.split_observed_wide_pole_contradiction` with the normalised weights in
`recentring`, `initial` and `witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinSchedule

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
open NormalisedJoinStep (normWeight norm_positive normStageBody normObservedInputs norm_observed_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One stage -/

/-- The split stage inputs on the concrete schedule from the density inputs of `gd` on the windows
of `gk`, the source of `gk`, the germ inputs, the overlap and the guards of `gk`. -/
theorem norm_scheduled_stage_body (ν : PTm 1) (gd gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs gd (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (germs : Γ ⊢[PRAAx] germInputs degreeProgram G (capProgram cap) (demand cap extra) t k x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (buffer (normWeight ν gd gk) (argumentBody gk) (inst3 degreeProgram (succ t) k x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT (succ t) x))
      (buffer (normWeight ν gd gk) (argumentBody gk) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT t x))
      (k+two))
    (guards : Γ ⊢[PRAAx] gridGuards gk (num 32*tail cap t k x) t x) :
    Γ ⊢[PRAAx] normStageBody ν gd gk (windowProgram gk cap) degreeProgram G (capProgram cap) (demand cap extra)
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

/-- The overlap of the normalised split quadrature of the stages `t` and `t+1` on the concrete schedule. -/
theorem norm_concrete_overlap (ν : PTm 1) (gd gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs gd (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (hC : Γ ⊢[PRAAx] length (inst3 G t (ap3 (demand cap extra) t k x) x) ≐
      succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)))
    (wide : Γ ⊢[PRAAx] diskCap (inst3 G t (ap3 (demand cap extra) t k x) x) (num 32) one (inst2 cap t x) one)
    (obs : Γ ⊢[PRAAx] stageObservation (normWeight ν gd gk) (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x)
    (guard : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k)
    (rec : Γ ⊢[PRAAx] chartRecentring (normWeight ν gd gk) (argumentBody gk)
      (inst3 (windowProgram gk cap) (succ t) k x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) k) :
    Γ ⊢[PRAAx] chartOverlap
      (buffer (normWeight ν gd gk) (argumentBody gk) (inst3 degreeProgram (succ t) k x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT (succ t) x))
      (buffer (normWeight ν gd gk) (argumentBody gk) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
        (inst3 (windowProgram gk cap) (succ t) k x) (pairT t x))
      (k+two) := by
  have positive := norm_positive ν gd gk _ (pairT t x) density.andE₁ ready density.andE₂
  have orders := schedule_orders (Γ := Γ) cap extra t k x
  exact stage_overlap (normWeight ν gd gk) (argumentBody gk) _ _ _ _ (halfDegree cap extra t k x) _ _ _ _ _ k
    (window_guard gk cap extra t k x) positive.andE₁ positive.andE₂ hC hcan wide obs orders.andE₁
    orders.andE₂.andE₁ orders.andE₂.andE₂.andE₁ orders.andE₂.andE₂.andE₂ guard rec

/-- The split stage inputs of the stage `t` under its observation, on the concrete schedule. -/
theorem norm_wide_stage_body (ν : PTm 1) (gd gk : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs gd (windowProgram gk cap) (demand cap extra) t k x)
    (ready : Γ ⊢[PRAAx] sourceReady gk (pairT t x))
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (guards : Γ ⊢[PRAAx] gridGuards gk (num 32*tail cap t k x) t x)
    (truncation : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k)
    (recentring : Γ ⊢[PRAAx] chartRecentring (normWeight ν gd gk) (argumentBody gk)
      (inst3 (windowProgram gk cap) (succ t) k x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) k)
    (obs : Γ ⊢[PRAAx] stageObservation (normWeight ν gd gk) (argumentBody gk) (windowProgram gk cap)
      degreeProgram G t (ap3 (demand cap extra) t k x) x) :
    Γ ⊢[PRAAx] normStageBody ν gd gk (windowProgram gk cap) degreeProgram G (capProgram cap) (demand cap extra)
      t k x :=
  norm_scheduled_stage_body ν gd gk cap extra G t k x density ready (germ_inputs G cap extra t k x germs)
    (norm_concrete_overlap ν gd gk cap extra G t k x density ready germs.andE₁ germs.andE₂.andE₁
      germs.andE₂.andE₂.andE₁ obs truncation recentring)
    guards

/-! ### The iteration on the concrete schedule -/

/-- The finite pole argument on the concrete schedule of the normalised split quadrature, with the recentring
of every stage `t < T` required only under the observation of the stage `t` at its demand. -/
theorem norm_observed_wide_pole_contradiction (ν : PTm 1) (gd gk : Grid) (phase cap : PTm 2) (extra G : PTm 3)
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
      (stageObservation (normWeight ν gd gk) (argumentBody gk) (windowProgram gk cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0)
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        chartRecentring (normWeight ν gd gk) (argumentBody gk)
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
      (buffer (normWeight ν gd gk) (argumentBody gk) (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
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
      (sum (phaseBody phase (normWeight ν gd gk) (argumentBody gk)) (inst3 (windowProgram gk cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have inputs : Γ ⊢[PRAAx] normObservedInputs ν gd gk (windowProgram gk cap) degreeProgram G (capProgram cap)
      (demand cap extra) T P x := by
    refine .allI (.impI (.impI ?_))
    exact norm_wide_stage_body ν gd gk cap extra G (var 0) _ _
      (density.allOpen.wk.wk.impE Prf.hyp1) (ready.allOpen.wk.wk.impE Prf.hyp1)
      (germs.allOpen.wk.wk.impE Prf.hyp1) (guards.allOpen.wk.wk.impE Prf.hyp1)
      (truncation.allOpen.wk.wk.impE Prf.hyp1) ((recentring.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0) Prf.hyp0
  exact norm_observed_pole_contradiction ν gd gk phase (windowProgram gk cap) degreeProgram G (capProgram cap)
    (demand cap extra) T P x B φ inputs hC₀ initial hs hn hv hC hcan germ (final_payment T P x hP) hc witness

#print axioms norm_scheduled_stage_body
#print axioms norm_concrete_overlap
#print axioms norm_wide_stage_body
#print axioms norm_observed_wide_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinSchedule
