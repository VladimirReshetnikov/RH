import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleFamily

/-!
# The Taylor arguments of the stage family do not move with the stage

For the stage family `ActualScheduleFamily.stageGrid g₀` every program entering the Taylor argument
`a_i(y) = (u/v) · logPoint(n_i, b, m, H)` (the shift, the grid clock, the offset, the log clock and
the horizon of the source) reads only the base datum `x` of the stage datum `y = (t,x)`.

Proved here, as object derivations for free terms (no hypothesis):

* `stage_argument`: `argument (stageGrid g₀) i y` is literally `argument g₀ i (sndT y)`;
* `stage_arguments_agree`: `KernelNodesReduction.argumentsAgree` for `stageGrid g₀` between the
  data `(t,x)` and `(t+1,x)`, on every window;
* `stage_node_pole_contradiction`: `KernelNodesPole.node_pole_contradiction` for the grid
  `stageGrid g₀`, without the hypothesis `agree`.

Not proved here: the hypotheses of `stage_node_pole_contradiction` are those of
`node_pole_contradiction` for `g = stageGrid g₀` except `agree`; in particular the per-node kernel
recentring `nodes` and the moment caps `caps`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesStage

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argument argumentBody argument_body_at nodeNum nodeDen meshScale
  nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards)
open ActualScheduleFamily (stageGrid at_datum)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt noSlack lengthSum)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree momentCaps subst_argumentsAgree)
open KernelNodesPole (node_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stage_argument (g₀ : Grid) (i y : PTm n) :
    argument (stageGrid g₀) i y = argument g₀ i (sndT y) := by
  simp only [argument,nodeNum,nodeDen,meshScale,stageGrid,at_datum]

theorem stage_argument_step (g₀ : Grid) (i t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (argumentBody (stageGrid g₀)) i (pairT (succ t) x) ≐
      inst2 (argumentBody (stageGrid g₀)) i (pairT t x) := by
  have e := congrInst2 (Γ := Γ) (argumentBody g₀) (.eqRefl i)
    ((snd_pair (succ t) x).eqTrans (snd_pair t x).eqSymm)
  simp only [argument_body_at,stage_argument] at e ⊢
  exact e

/-- The arguments of the stage family agree at `(t,x)` and `(t+1,x)`. -/
theorem stage_arguments_agree (g₀ : Grid) (M t x : PTm n) :
    Γ ⊢[PRAAx] argumentsAgree (argumentBody (stageGrid g₀)) M (pairT t x) (pairT (succ t) x) := by
  unfold argumentsAgree
  ipra_enter [hi] using [subst_pairT,Syn.subst_shift,Syn.shift_subst]
  exact stage_argument_step g₀ (var 0) _ _

/-- `node_pole_contradiction` for the stage family `stageGrid g₀`, with the agreement of the
arguments derived. -/
theorem stage_node_pole_contradiction (g₀ : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B L : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) (constantCap c)) (demand (constantCap c) noSlack) (var 0)
        (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) noSlack) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g₀) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (nodeKernelRecentring (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) noSlack) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift L)))
    (caps : Γ ⊢[PRAAx] onSchedule T
      (momentCaps (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (Syn.shift L)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) noSlack) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) noSlack) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 degreeProgram zero (horizon (demand (constantCap c) noSlack) T P zero x) x)
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) zero (horizon (demand (constantCap c) noSlack) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) noSlack) T P zero x) x)
      (horizon (demand (constantCap c) noSlack) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g₀) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x))) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀)))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  node_pole_contradiction (stageGrid g₀) phase c G T P x B L φ density germs guards nodes
    (.allI (.impI (stage_arguments_agree g₀ _ _ _))) caps hC₀ initial hs hn hC hcan germ final hc witness

#print axioms stage_arguments_agree
#print axioms stage_node_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesStage
