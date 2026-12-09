import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeArgumentsReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleStage

/-!
# The pole contradiction on the slack schedule with the kernel comparison as the node input

`SlackScheduleStage.taylor_stage_node_pole_contradiction` asks, at every stage `t < T` where the
kernel is not saturated, for the per-node kernel recentring
`KernelNodesReduction.nodeKernelRecentring`: for every degree `j ≤ d'` and node `i < M`,
`|w_i(t+1) - w_i(t) E_(K_j)(a_i/2)| ≤ w_i(t)/2^s` with `K_j = (d+1) ∸ j`. Here that input is
replaced by the comparison with ONE long truncation,

  `nodeKernelExp … M (d+1) (t,x) (t+1,x) (s+1)`:  `|w_i(t+1) - w_i(t) E_(d+1)(a_i/2)| ≤ w_i(t)/2^(s+1)`

for every node `i < M` (`NodeArgumentsReduction.nodeKernelExp`), and one guard on the base datum,

  `offsetRoom g₀ x`:  `o₀ ≤ b₀` (the offset of the nodes is at most the dyadic denominator).

Proved here, as an object derivation for free terms:

* `taylor_stage_exp_pole_contradiction`: the pole contradiction of `SlackScheduleStage` with the
  hypothesis `nodes` replaced by `nodes` in the form above (under the non-saturation of the kernel
  of its stage) and the guard `offset`. At each stage `t < T` the old node statement is derived
  by `NodeArgumentsReduction.stage_recentring`: the half Taylor arguments of the window of the
  stage `t+1` satisfy `|a_i/2| ≤ R` (`NodeArgumentsHarmonic.stage_half_bounded`, with
  `sourceReady` from `density` and `1 ≤ u` from `guards`), the truncation tails are controlled by
  the degree gap of the slack schedule, and the weights and arguments are nonnegative by the near
  rows of `density`.

Not proved here (the complete list of hypotheses of `taylor_stage_exp_pole_contradiction`): on
the schedule, `density`, `germs`, `guards`, `nodes` (the kernel comparison with the long
truncation, under the non-saturation of its stage), `caps`; the guards `saturation` and
`offset`; `hC₀`, `initial` at the stage zero; `hs`, `hn`, `hC`, `hcan`, `germ` at the stage `T`;
the lower bound `final` on `P`; the pole test `hc`, `witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeArgumentsStage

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
open ChartRecentringGuard (constantCap capAt subst_capAt lengthSum)
open KernelNodesReduction (nodeKernelRecentring momentCaps)
open SlackScheduleProgram (taylorSlack slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom kernelUnsaturated taylor_stage_node_pole_contradiction)
open NodeArgumentsHarmonic (offsetRoom subst_offsetRoom)
open NodeArgumentsReduction (nodeKernelExp stage_recentring)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `taylor_stage_node_pole_contradiction` with the per-node kernel recentring replaced by the
comparison with the long truncation `E_(d+1)` at the precision `s+1`, and the offset guard
`o₀ ≤ b₀`. -/
theorem taylor_stage_exp_pole_contradiction (g₀ : Grid) (phase : PTm 2) (c ℓ : PTm 1) (G : PTm 3)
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
        nodeKernelExp (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (succ (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x)))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ (nodePrecision ℓ (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x)))))
    (offset : Γ ⊢[PRAAx] offsetRoom g₀ x)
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
  have offset' : Γ.map Fm.shift ⊢[PRAAx] offsetRoom g₀ (Syn.shift x) := by
    simpa only [Fm.shift,subst_offsetRoom,Syn.shift] using offset.shift
  have hcap : Syn.shift (capAt ℓ x) = capAt ℓ (Syn.shift x) := by
    simp only [Syn.shift,subst_capAt]
  have nodes' : Γ ⊢[PRAAx] onSchedule T
      (kernelUnsaturated g₀ (var 0) (Syn.shift x) ⟶
        nodeKernelRecentring (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) ℓ)) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift (capAt ℓ x))) := by
    refine .allI (.impI (.impI ?_))
    rw [hcap]
    exact stage_recentring g₀ (constantCap c) ℓ (var 0) _ (Syn.shift x) _
      (density.allOpen.wk.wk.impE Prf.hyp1) (guards.allOpen.wk.wk.impE Prf.hyp1) offset'.wk.wk
      ((nodes.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0)
  exact taylor_stage_node_pole_contradiction g₀ phase c ℓ G T P x B φ density germs guards nodes' caps
    saturation hC₀ initial hs hn hC hcan germ final hc witness

#print axioms taylor_stage_exp_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeArgumentsStage
