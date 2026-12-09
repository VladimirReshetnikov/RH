import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MomentCapsSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeArgumentsReduction

/-!
# The stage family without the moment caps, with the kernel comparison as the node input

Two reductions of `SlackScheduleStage.taylor_stage_node_pole_contradiction` are combined here.

* `MomentCapsSchedule.capped_stage_pole_contradiction` fixes the cap exponent
  `ℓ = capLength c = binaryLength (c(x)+1)` and derives the moment caps inside the step of the
  iteration; its node input is the per-node kernel recentring `nodeKernelRecentring`, required only
  at the stages where the kernel is not saturated and only under the observation of the stage.
* `NodeArgumentsReduction.stage_recentring` derives that recentring at the stage `t` from the
  comparison with ONE long truncation `E_(d+1)` at the precision `s+1`,

    `nodeKernelExp w a M (d+1) (t,x) (t+1,x) (s+1)`:
      `|w_i(t+1,x) - w_i(t,x) E_(d+1)(a_i(t,x)/2)| ≤ w_i(t,x)/2^(s+1)` for every node `i < M`,

  from the density inputs and the grid guards of the stage `t` and the offset guard
  `offsetRoom g₀ x` (`o₀ ≤ b₀`).

Write `D = demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))`,
`k_t = horizon D T P (t+1) x`, `p_t = D(t,k_t,x)`,
`M_(t+1) = windowProgram (stageGrid g₀) (constantCap c) (t+1,k_t,x)`, `d_t = degreeProgram(t,p_t,x)`,
`d'_t = degreeProgram(t+1,k_t,x)`, `s_t = nodePrecision (capLength c) k_t d'_t x
= (k_t+3) + (d'_t+1) + binaryLength(c(x)+1)`, and `w`, `a` the weight and argument bodies of
`stageGrid g₀`.

Proved here, as an object derivation for free terms:

* `exp_stage_pole_contradiction`: the pole contradiction of `capped_stage_pole_contradiction` with
  its node input replaced by: for every `t < T`,

    `kernelUnsaturated g₀ t x ⟶ stageObservation w a (windowProgram …) degreeProgram G t p_t x ⟶
       nodeKernelExp w a M_(t+1) (d_t+1) (t,x) (t+1,x) (s_t+1)`,

  and the offset guard `offsetRoom g₀ x`. Neither the moment caps nor the node row of degree `j`
  is a hypothesis.

Not proved here (the complete list of hypotheses of `exp_stage_pole_contradiction`): on the
schedule, `density`, `germs`, `guards`, `nodes` (the kernel comparison with the long truncation,
under the non-saturation and the observation of its stage); the guards `saturation`
(`T·u₀w₀ ≤ j₀·2v₀`) and `offset` (`o₀ ≤ b₀`); `hC₀`, `initial` at the stage zero; `hs`, `hn`,
`hC`, `hcan`, `germ` at the stage `T`; the lower bound `final` on `P`; the pole test `hc`,
`witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpCombined

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards)
open ActualScheduleFamily (stageGrid)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt subst_capAt lengthSum)
open SlackScheduleProgram (taylorSlack slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength capped_stage_pole_contradiction)
open NodeArgumentsHarmonic (offsetRoom subst_offsetRoom)
open NodeArgumentsReduction (nodeKernelExp stage_recentring)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `capped_stage_pole_contradiction` with the per-node kernel recentring replaced by the
comparison with the long truncation `E_(d+1)` at the precision `s+1` (under the non-saturation
and the observation of the stage), and the offset guard `o₀ ≤ b₀`. -/
theorem exp_stage_pole_contradiction (g₀ : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g₀) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (kernelUnsaturated g₀ (var 0) (Syn.shift x) ⟶
        stageObservation (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀)) (windowProgram (stageGrid g₀) (constantCap c))
          degreeProgram G (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x) ⟶
        nodeKernelExp (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (succ (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x)))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x)))))
    (offset : Γ ⊢[PRAAx] offsetRoom g₀ x)
    (saturation : Γ ⊢[PRAAx] kernelRoom g₀ T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g₀) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g₀) (capLength c) x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have offset' : Γ.map Fm.shift ⊢[PRAAx] offsetRoom g₀ (Syn.shift x) := by
    simpa only [Fm.shift,subst_offsetRoom,Syn.shift] using offset.shift
  have hcap : Syn.shift (capAt (capLength c) x) = capAt (capLength c) (Syn.shift x) := by
    simp only [Syn.shift,subst_capAt]
  refine capped_stage_pole_contradiction g₀ phase c G T P x B φ density germs guards ?_ saturation hC₀ initial
    hs hn hC hcan germ final hc witness
  refine .allI (.impI (.impI (.impI ?_)))
  rw [hcap]
  exact stage_recentring g₀ (constantCap c) (capLength c) (var 0) _ (Syn.shift x) _
    (density.allOpen.wk.wk.wk.impE Prf.hyp2) (guards.allOpen.wk.wk.wk.impE Prf.hyp2) offset'.wk.wk.wk
    (((nodes.allOpen.wk.wk.wk.impE Prf.hyp2).impE Prf.hyp1).impE Prf.hyp0)

#print axioms exp_stage_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpCombined
