import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MomentCapsPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleStage

/-!
# The stage family on the slack schedule without the moment caps

`SlackScheduleStage.taylor_stage_node_pole_contradiction` is the finite pole argument for the stage
family `ActualScheduleFamily.stageGrid g₀` on the schedule with the constant cap `c(x)` and the
Taylor slack `taylorSlack (constantCap c) (stageGrid g₀) ℓ`. It takes the moment caps
`c_j(M_(t+1),(t,x)) ≤ 2^ℓ(x)` (`caps`) on the schedule. Here the cap exponent is the program

  `capLength c (x) = binaryLength (c(x)+1)`,  so that  `c(x)+1 ≤ 2^(capLength c (x))`
  (`cap_length_room`, from `GaussianRootSchedule.binary_length_correct`),

and the moment caps are derived inside the step of the iteration from the observation of the stage
(`MomentCapsStage.stage_moment_caps`, through `MomentCapsPole.taylor_observed_pole_contradiction`).

Proved here, as object derivations for free terms:

* `cap_length_room`: `capRoom c (capLength c) x`, i.e. `c(x)+1 ≤ 2^binaryLength(c(x)+1)`;
* `capped_stage_pole_contradiction`: `taylor_stage_node_pole_contradiction` with `ℓ = capLength c`,
  without `caps`, with the agreement of the Taylor arguments derived
  (`KernelNodesStage.stage_arguments_agree`), and with the node input required only at the stages
  where the kernel is not saturated and only under the observation of the stage.

The remaining node input. Write `D = demand (constantCap c) (taylorSlack (constantCap c)
(stageGrid g₀) (capLength c))`, `k_t = horizon D T P (t+1) x`, `p_t = D(t,k_t,x)`,
`M_(t+1) = windowProgram (stageGrid g₀) (constantCap c) (t+1,k_t,x)`, `d_t = degreeProgram(t,p_t,x)`,
`d'_t = degreeProgram(t+1,k_t,x)`, `w`, `a` the weight and argument bodies of `stageGrid g₀`. The
hypothesis `nodes` is: for every `t < T`,

  `kernelUnsaturated g₀ t x ⟶ stageObservation w a (windowProgram …) degreeProgram G t p_t x ⟶
     nodeKernelRecentring w a M_(t+1) d_t d'_t (t,x) (t+1,x) ((k_t+3) + (d'_t+1) + binaryLength(c(x)+1))`,

where `(t+1)·u₀w₀ ≤ j₀·2v₀` is the non-saturation of the kernel, the observation is the coefficient
table `|c_j(N_t,(t,x)) - γ_j(G(t,p_t,x))| ≤ 8^j/2^(p_t)` for `j ≤ d_t`, and the node statement
says: for every `j ≤ d'_t` and every node `i < M_(t+1)`,
`|w_i(t+1,x) - w_i(t,x) E_(d_t+1-j)(a_i(t,x)/2)| ≤ w_i(t,x) / 2^((k_t+3)+(d'_t+1)+binaryLength(c(x)+1))`.

Not proved here (the complete list of hypotheses of `capped_stage_pole_contradiction`): on the
schedule, `density`, `germs` (the wide germ inputs), `guards`, `nodes` (in the conditional form
above); the guard `saturation` (`T·u₀w₀ ≤ j₀·2v₀`); `hC₀`, `initial` at the stage zero; `hs`, `hn`,
`hC`, `hcan`, `germ` at the stage `T`; the lower bound `final` on `P`; the pole test `hc`, `witness`.
Compared with `taylor_stage_node_pole_contradiction`, `caps` is gone and `nodes` is weaker.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MomentCapsSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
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
open ChartRecentringGuard (constantCap capAt lengthSum)
open KernelNodesReduction (nodeKernelRecentring)
open KernelNodesStage (stage_arguments_agree)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackScheduleStage (kernelRoom subst_kernelRoom kernelUnsaturated)
open MomentCapsPole (capRoom taylor_observed_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The cap exponent -/

/-- The cap exponent `binaryLength (c(x)+1)` as a program of the datum. -/
def capLength (c : PTm 1) : PTm 1 := binaryLength (succ c)

theorem cap_length_at (c : PTm 1) (x : PTm n) : capAt (capLength c) x = binaryLength (succ (capAt c x)) := by
  simp [capLength,capAt,subst_binaryLength]

/-- `c(x)+1 ≤ 2^binaryLength(c(x)+1)`. -/
theorem cap_length_room (c : PTm 1) (x : PTm n) : Γ ⊢[PRAAx] capRoom c (capLength c) x := by
  unfold capRoom
  rw [cap_length_at]
  exact (binary_length_correct (succ (capAt c x))).andE₁

/-! ### The stage family -/

/-- `SlackScheduleStage.taylor_stage_node_pole_contradiction` with the cap exponent
`ℓ = capLength c` and without the moment caps: they are derived inside the step from the
observation of the stage, under which (and under the non-saturation of the kernel) the per-node
kernel recentring is required. -/
theorem capped_stage_pole_contradiction (g₀ : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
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
        nodeKernelRecentring (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift (capAt (capLength c) x))))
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
  refine taylor_observed_pole_contradiction (stageGrid g₀) phase c (capLength c) G T P x B φ density germs guards
    (.allI (.impI ?_)) (.allI (.impI (stage_arguments_agree g₀ _ _ _))) (cap_length_room c x) hC₀ initial hs hn hC
    hcan germ final hc witness
  have sat : Γ.map Fm.shift ⊢[PRAAx] kernelRoom g₀ (Syn.shift T) (Syn.shift x) := by
    simpa only [Fm.shift,subst_kernelRoom,Syn.shift] using saturation.shift
  have unsat : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx] kernelUnsaturated g₀ (var 0) (Syn.shift x) :=
    le_trans (mul_le_mul_right _ Prf.hyp0) sat.wk
  exact (nodes.allOpen.wk.impE Prf.hyp0).impE unsat

#print axioms cap_length_room
#print axioms capped_stage_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MomentCapsSchedule
