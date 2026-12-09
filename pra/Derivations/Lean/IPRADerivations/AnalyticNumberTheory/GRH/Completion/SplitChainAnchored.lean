import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitChainMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainArguments

/-!
# The anchored stage family on the slack schedule

Notation of `AnchoredChainGrid`: the base grid `g`, the anchor program `r`, the anchored grid
`g' = anchorGrid g r`, the anchored stage family `anchoredStage g r = stageGrid g'` with the weights
`anchoredWeightBody g r = splitWeightBody (stageGrid g) (anchoredStage g r)` (density and Jacobian of
the unanchored stage family, kernel of the anchored one) and the arguments
`anchoredArgumentBody g r = argumentBody (anchoredStage g r)`. The schedule: constant cap `c`, cap
exponent `capLength c`, slack `taylorSlack (constantCap c) (stageGrid g) (capLength c)` (the same
program for the anchored stage family, `AnchoredChainArguments.anchored_slack_eq`), demand `D`, windows
`windowProgram (anchoredStage g r) (constantCap c)` (cut by the anchored arguments).

The split chain (`SplitChainMoments.split_taylor_observed_pole_contradiction`) is instantiated at the
pair `gd = stageGrid g`, `gk = anchoredStage g r`. Its two inputs of the kernel grid are discharged
here: `sourceReady gk (t,x)` from `sourceReady g x` (read off the stage `T`, `base_ready_of_stage`)
and `clockRoom g r x`; `gridGuards gk` from `gridGuards (stageGrid g)`, `sourceReady g x` and
`clockRoom` (`AnchoredChainArguments.anchored_grid_guards`); `1 ≤ v'(gk)` at the stage `T` is the
same inequality for `stageGrid g`.

Proved here, as object derivations for free terms:

* `anchored_node_recentring`: the copy of `NodeArgumentsReduction.stage_recentring` for the anchored
  stage family: the per-node kernel recentring `nodeKernelRecentring` at the precision
  `s = nodePrecision ℓ k d' x` from the comparison `nodeKernelExp` with the long truncation `E_(d+1)` at
  the precision `s+1`, the density inputs of `stageGrid g` on the anchored window, `1 ≤ u`,
  `clockRoom g r x` and `anchorRoom g r x`. The offset guard `o ≤ b` is not used: the half-argument
  bound is `AnchoredChainArguments.half_bounded_anchored`;
* `anchored_capped_pole_contradiction`: the copy of `MomentCapsSchedule.capped_stage_pole_contradiction`
  for the anchored stage family (moment caps derived, agreement of the arguments derived from
  `KernelNodesStage.stage_arguments_agree g'`, node input under the non-saturation and the
  observation).

Not proved here (hypotheses of `anchored_capped_pole_contradiction`): on the schedule, `density`
(source and near rows of `stageGrid g` on the anchored windows), `germs`, `guards` (of
`stageGrid g`), `nodes` (the per-node kernel recentring of the anchored weights under the
non-saturation and the observation); `clock` (`v + r ≤ p`); `saturation`; `hC₀`, `initial`; `hs`,
`hn` (of `stageGrid g` at the stage `T`, on the anchored window), `hC`, `hcan`, `germ`; `final`; the
pole test `hc`, `witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainAnchored

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady subst_sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards window_guard)
open ActualScheduleFamily (stageGrid source_ready_stage)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open KernelNodesReduction (nodeKernelRecentring)
open KernelNodesStage (stage_arguments_agree)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision degree_gap)
open SlackScheduleStage (kernelRoom subst_kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength cap_length_room)
open NodeArgumentsReduction (nodeKernelExp near_rows_mono radius_positive recentring_of_exp)
open AnchoredChainGrid (anchorGrid anchorRoom clockRoom subst_clockRoom anchoredStage anchoredWeightBody
  anchoredArgumentBody anchored_positive_grid base_ready_of_stage anchor_source_ready)
open AnchoredChainArguments (half_bounded_anchored anchored_grid_guards)
open SplitChainMoments (split_taylor_observed_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One stage -/

/-- **The per-node kernel recentring of the anchored stage family** from the comparison with the
long truncation, with `anchorRoom` and `clockRoom` in place of the offset guard. -/
theorem anchored_node_recentring (g : Grid) (r : PTm 1) (cap : PTm 2) (ℓ : PTm 1) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs (stageGrid g) (windowProgram (anchoredStage g r) cap)
      (demand cap (taylorSlack cap (stageGrid g) ℓ)) t k x)
    (pos : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hc : Γ ⊢[PRAAx] clockRoom g r x) (room : Γ ⊢[PRAAx] anchorRoom g r x)
    (exp : Γ ⊢[PRAAx] nodeKernelExp (anchoredWeightBody g r) (anchoredArgumentBody g r)
      (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x)
      (succ (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid g) ℓ)) t k x) x))
      (pairT t x) (pairT (succ t) x)
      (succ (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x))) :
    Γ ⊢[PRAAx] nodeKernelRecentring (anchoredWeightBody g r) (anchoredArgumentBody g r)
      (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid g) ℓ)) t k x) x)
      (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x)
      (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x) := by
  let extra := taylorSlack cap (stageGrid g) ℓ
  let M := inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x
  have hs : Γ ⊢[PRAAx] sourceReady (stageGrid g) (pairT t x) := density.andE₁
  have hn' := near_rows_mono (stageGrid g) M _ (pairT t x) (window_guard (anchoredStage g r) cap extra t k x)
    density.andE₂
  have positive := anchored_positive_grid g r M t x hs hn'
  exact recentring_of_exp _ _ _ _ _ _ _ _ (taylorRadius cap (anchoredStage g r) t k x) positive.andE₁
    positive.andE₂ (half_bounded_anchored g r cap t k x (base_ready_of_stage g t x hs) hc room pos)
    (radius_positive cap (anchoredStage g r) t k x) (degree_gap cap (stageGrid g) ℓ t k x) exp

/-! ### The schedule -/

/-- **The anchored stage family on the slack schedule**, with the moment caps derived and the
per-node kernel recentring required only under the non-saturation and the observation. -/
theorem anchored_capped_pole_contradiction (g : Grid) (r : PTm 1) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g) (windowProgram (anchoredStage g r) (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (kernelUnsaturated g (var 0) (Syn.shift x) ⟶
        stageObservation (anchoredWeightBody g r) (anchoredArgumentBody g r) (windowProgram (anchoredStage g r) (constantCap c))
          degreeProgram G (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x) ⟶
        nodeKernelRecentring (anchoredWeightBody g r) (anchoredArgumentBody g r)
        (inst3 (windowProgram (anchoredStage g r) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))+Syn.shift (capAt (capLength c) x))))
    (clock : Γ ⊢[PRAAx] clockRoom g r x)
    (saturation : Γ ⊢[PRAAx] kernelRoom g T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (anchoredWeightBody g r) (anchoredArgumentBody g r)
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x)
        (inst3 (windowProgram (anchoredStage g r) (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g) (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g) (inst3 (windowProgram (anchoredStage g r) (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (anchoredStage g r) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (anchoredWeightBody g r) (anchoredArgumentBody g r)) (inst3 (windowProgram (anchoredStage g r) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have hsx : Γ ⊢[PRAAx] sourceReady g x := base_ready_of_stage g T x hs
  have hsx' : Γ.map Fm.shift ⊢[PRAAx] sourceReady g (Syn.shift x) := by
    simpa only [Fm.shift,subst_sourceReady,Syn.shift] using hsx.shift
  have hc' : Γ.map Fm.shift ⊢[PRAAx] clockRoom g r (Syn.shift x) := by
    simpa only [Fm.shift,subst_clockRoom,Syn.shift] using clock.shift
  have ready : Γ ⊢[PRAAx] onSchedule T (sourceReady (anchoredStage g r) (pairT (var 0) (Syn.shift x))) :=
    .allI (.impI (source_ready_stage _ (var 0) _ (anchor_source_ready g r _ hsx'.wk hc'.wk)))
  refine split_taylor_observed_pole_contradiction (stageGrid g) (anchoredStage g r) phase c (capLength c) G T P x B φ
    density ready germs
    (.allI (.impI (anchored_grid_guards g r _ (var 0) _ hsx'.wk hc'.wk (guards.allOpen.wk.impE Prf.hyp0))))
    (.allI (.impI ?_)) (.allI (.impI (stage_arguments_agree (anchorGrid g r) _ _ _))) (cap_length_room c x) hC₀
    initial hs hn hs.andE₂.andE₂.andE₁ hC hcan germ final hc witness
  have sat : Γ.map Fm.shift ⊢[PRAAx] kernelRoom g (Syn.shift T) (Syn.shift x) := by
    simpa only [Fm.shift,subst_kernelRoom,Syn.shift] using saturation.shift
  have unsat : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx] kernelUnsaturated g (var 0) (Syn.shift x) :=
    le_trans (mul_le_mul_right _ Prf.hyp0) sat.wk
  exact (nodes.allOpen.wk.impE Prf.hyp0).impE unsat

#print axioms anchored_node_recentring
#print axioms anchored_capped_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainAnchored
