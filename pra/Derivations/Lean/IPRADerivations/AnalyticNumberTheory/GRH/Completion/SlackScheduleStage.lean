import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackSchedulePole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesStage

/-!
# The stage family on the slack schedule, with the kernel saturation as a guard

For the stage family `ActualScheduleFamily.stageGrid g₀` the kernel exponent of the stage `t` has
the numerator `j₀ · 2v₀ ∸ t · u₀ w₀` (truncated subtraction). While
`(t+1) · u₀ w₀ ≤ j₀ · 2v₀` (`kernelUnsaturated g₀ t x`, the hypothesis of
`ActualScheduleFamily.kernel_step`) one stage lowers the exponent by exactly `u₀/(2v₀)`; once it
fails the numerator is truncated at `0`, the weights of consecutive stages can coincide, and the node
row `|w'_i - w_i E_K(a_i/2)| ≤ w_i/2^s` is false. The node statement is therefore required here only
at the stages where the kernel is not saturated, and the saturation is excluded on the whole schedule
by one guard on the base datum:

  `kernelRoom g₀ T x`:  `T · u₀ w₀ ≤ j₀ · 2v₀`,

which gives `kernelUnsaturated g₀ t x` at every stage `t < T`.

Proved here, as an object derivation for free terms:

* `taylor_stage_node_pole_contradiction`: `SlackSchedulePole.taylor_node_pole_contradiction` for
  the grid `stageGrid g₀`, with the agreement of the Taylor arguments derived
  (`KernelNodesStage.stage_arguments_agree`), the per-node kernel recentring `nodes` required only
  under `kernelUnsaturated g₀ t x`, and the guard `saturation`.

On this schedule the remaining node statement is no longer refuted by the degree count (see
`SlackSchedulePole`, `SlackScheduleProgram.order_gap`, `SlackScheduleTail.schedule_node_tail`), nor
by the saturation of the kernel.

Not proved here (the complete list of hypotheses of `taylor_stage_node_pole_contradiction`): on the
schedule, `density`, `germs`, `guards`, `nodes` (under the non-saturation of its stage), `caps`; the
guard `saturation`; `hC₀`, `initial` at the stage zero; `hs`, `hn`, `hC`, `hcan`, `germ` at the
stage `T`; the lower bound `final` on `P`; the pole test `hc`, `witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleStage

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards)
open ActualScheduleFamily (stageGrid)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree momentCaps)
open KernelNodesStage (stage_arguments_agree)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackSchedulePole (taylor_node_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `S · u₀ w₀ ≤ j₀ · 2v₀` at the base datum `x`. -/
def kernelRoom (g₀ : Grid) (S x : PTm n) : Fm PTm n :=
  le (S*(scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x))
    (scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x))
ipra_subst kernelRoom [subst_scalarAt]

/-- The kernel of the stage `t` is not saturated: `(t+1) · u₀ w₀ ≤ j₀ · 2v₀`, the hypothesis of
`ActualScheduleFamily.kernel_step`. -/
def kernelUnsaturated (g₀ : Grid) (t x : PTm n) : Fm PTm n := kernelRoom g₀ (succ t) x

/-- `taylor_node_pole_contradiction` for the stage family `stageGrid g₀`, with the agreement of the
arguments derived and the node statement required only at the stages where the kernel is not
saturated, under the guard `T · u₀ w₀ ≤ j₀ · 2v₀`. -/
theorem taylor_stage_node_pole_contradiction (g₀ : Grid) (phase : PTm 2) (c ℓ : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g₀) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (kernelUnsaturated g₀ (var 0) (Syn.shift x) ⟶
        nodeKernelRecentring (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift (capAt ℓ x))))
    (caps : Γ ⊢[PRAAx] onSchedule T
      (momentCaps (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (Syn.shift (capAt ℓ x))))
    (saturation : Γ ⊢[PRAAx] kernelRoom g₀ T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) T P zero x) x)
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g₀) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g₀) ℓ x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have nodes' : Γ ⊢[PRAAx] onSchedule T
      (nodeKernelRecentring (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift (capAt ℓ x))) := by
    refine .allI (.impI ?_)
    have sat : Γ.map Fm.shift ⊢[PRAAx] kernelRoom g₀ (Syn.shift T) (Syn.shift x) := by
      simpa only [Fm.shift,subst_kernelRoom,Syn.shift] using saturation.shift
    have unsat : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx] kernelUnsaturated g₀ (var 0) (Syn.shift x) :=
      le_trans (mul_le_mul_right _ Prf.hyp0) sat.wk
    exact (nodes.allOpen.wk.impE Prf.hyp0).impE unsat
  exact taylor_node_pole_contradiction (stageGrid g₀) phase c ℓ G T P x B φ density germs guards nodes'
    (.allI (.impI (stage_arguments_agree g₀ _ _ _))) caps hC₀ initial hs hn hC hcan germ final hc witness

#print axioms taylor_stage_node_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleStage
