import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityFreeNode

/-!
# The agreement form of the node-source continuation without the scalar inequality at the nodes

Notation of `AgreementEndpointNode`. Its theorems `node_join_final_positive11`,
`node_join_agreement11`, `germ_join_agreement` take the node-wise guards

  `unitAtNodes : guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x`,
  `scalar : guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
     (nodeWindow g s₀ c T P x) x`

and the second source guard `srcG`, and pass the three, with `srcF`, `clock` and the anchor floor,
to `ScalarElevenNode.node_density_window11` only, which returns
`positiveTerms (nodeDensityBody (nodeGrid g s₀ c T P) s₀) N x`. By
`PositivityFreeNode.node_density_window_free` that positivity follows from `1 ≤ q(s₀)(x)`, the first
conjunct of `srcF`. The three theorems are restated here without `unitAtNodes`, `scalar`, `srcG`
and without the program `M`, which occurs only in the two guards. The proofs are those of the
originals with the one argument replaced.

## Results (arbitrary terms, arbitrary context)

* `node_join_final_positive_free`: the weights `w̃_i` and the arguments `a_i` of the window of the
  last stage are nonnegative reals, from `srcF` and `hv` (`clock` is not read either);
* `node_join_agreement_free`: the agreement at the last stage with the germ
  `nodeSelfGerm g s₀ c T P G'` (`node_join_agreement11`);
* `germ_join_agreement_free`: the same with the germ hypotheses and the conclusion on the free germ
  program `G'` (`germ_join_agreement`).

Not proved here (the hypotheses of `node_join_agreement_free`): (i) `srcF`, `clock`; (ii) `germsPos`,
`hC₁`, `overlap`, `hC`; (v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`, `hc1`. The starting
agreement `overlap` is unchanged: it compares the window of the stage zero with the germ of the
stage one, and no theorem of this file says anything about how it is obtained.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (positiveTerms)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open BlockNodesGuard (demand_floor)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotTransfer (chartOverlap)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open MomentCapsSchedule (capLength)
open ContinuationAssembly (contSlack contDemand nextDemand firstDemand)
open OneBlockJoin (joinBound)
open OneBlockNodesStage (schedule_nodes)
open WindowGuardsPole (final_large)
open DecayCapJoin (first_demand_step)
open InitialGermSelf (stage_initial stage_length length_of_eq)
open FreeNumeratorJoin (schedule_from_zero)
open NodeJoinCap (nodeDensityBody)
open NodeJoinPole (rho_final_positive)
open NodeJoinGrid (nodeExp nodeGrid node_source_ready node_anchor_room node_clock_room
  node_log_clock_paid node_kernel_clock_paid node_schedule_guards node_schedule_horizon)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeSelf nodeSelfGerm nodeStageOne node_slack_eq node_slack_offset_eq
  node_zero_germ_inputs)
open ModelJoinGerms (stage_germ_pos positive_germs_on_schedule)
open AgreementEndpointAnchored (rho_anchored_agreement)
open AgreementEndpointNode (agreement_germ_of_eq)
open PositivityFreeNode (node_density_window_free)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The positivity of the window of the last stage -/

/-- **The weights and the arguments of the window of the last stage are nonnegative reals**, from
the first source guard and `1 ≤ v'` (`AgreementEndpointNode.node_join_final_positive11` without
`srcG`, `clock`, `unitAtNodes`, `scalar`). -/
theorem node_join_final_positive_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx]
      positiveTerms (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (scalarAt T x) x) ⋏
      positiveTerms (nodeJoinArgument g s₀ c T P)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (scalarAt T x) x) :=
  rho_final_positive (Γ := Γ) (nodeNorm g s₀) (nodeDensityBody (nodeGrid g s₀ c T P) s₀)
    (nodeGrid g s₀ c T P) (nodeExp g s₀) (constantCap c) (contSlack g c) (scalarAt T x) (scalarAt P x) x
    (scalarAt (joinBound g c T P) x)
    (node_density_window_free (nodeGrid g s₀ c T P) s₀ _ x srcF.andE₁)
    (node_source_ready g s₀ c T P x srcF hv).andE₂.andE₂.andE₁
    (demand_floor (Γ := Γ) (constantCap c) (contSlack g c) T P x)

/-! ### The agreement at the last stage -/

/-- **The agreement at the last stage of the node-source continuation with a fixed anchor, without
the scalar inequality at the nodes** (`AgreementEndpointNode.node_join_agreement11` without `srcG`,
`unitAtNodes`, `scalar`): the window polynomial of the stage `T(x)` agrees with the germ
`nodeSelfGerm g s₀ c T P G'` of that stage on the inner disk. -/
theorem node_join_agreement_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G' : PTm 3) (x : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    -- (ii) the germs: the stages `0 < t < T(x)`, the stage-one inputs, the length at the stage `T(x)`
    (germsPos : Γ ⊢[PRAAx] onSchedule (scalarAt T x) (lt zero (var 0) ⟶
      wideGermInputs (nodeSelfGerm g s₀ c T P G') (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x)
        (Syn.shift x)))
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    (hC : Γ ⊢[PRAAx] length (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x)) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (scalarAt T x) x))
      (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) := by
  have hsx := node_source_ready g s₀ c T P x srcF hv
  have both := schedule_nodes (nodeGrid g s₀ c T P) (nodeExp g s₀) c (scalarAt T x) (scalarAt P x) x hsx
    (node_clock_room g s₀ c T P x) (node_anchor_room g s₀ c T P x) hu hv hw (final_large g c (scalarAt P x) x final)
    (node_schedule_horizon g s₀ c T P x) (node_log_clock_paid g s₀ c T P x) (node_kernel_clock_paid g s₀ c T P x)
  have main := rho_anchored_agreement (Γ := Γ) (nodeNorm g s₀) (nodeDensityBody (nodeGrid g s₀ c T P) s₀)
    (nodeGrid g s₀ c T P) (nodeExp g s₀) c (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x
    (scalarAt (joinBound g c T P) x)
  rw [node_slack_eq, node_slack_offset_eq] at main
  exact main
    (node_density_window_free (nodeGrid g s₀ c T P) s₀ _ x srcF.andE₁)
    (demand_floor (Γ := Γ) (constantCap c) (contSlack g c) T P x) hsx
    (schedule_from_zero _ (constantCap c) (contDemand g c) (scalarAt T x) (scalarAt P x) x
      (node_zero_germ_inputs g s₀ c T P G' (nodeStageOne g c T P x) x srcF clock hv hw margin hc1
        (first_demand_step g c T P x hT) hC₁ overlap)
      germsPos)
    (node_schedule_guards g s₀ c T P x hu)
    (.allI (.impI (.impI (both.allOpen.wk.wk.impE Prf.hyp1).andE₂)))
    (.allI (.impI (both.allOpen.wk.impE Prf.hyp0).andE₁))
    (node_anchor_room g s₀ c T P x) (node_clock_room g s₀ c T P x) room
    (stage_length _ _ _ G' (firstDemand g c T P x) x)
    (stage_initial _ _ _ G' (firstDemand g c T P x) x)
    hC final

/-- **The agreement at the last stage with the germ hypotheses stated on the free germ program `G'`,
without the scalar inequality at the nodes** (`AgreementEndpointNode.germ_join_agreement` without
`srcG`, `unitAtNodes`, `scalar`). -/
theorem germ_join_agreement_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G' : PTm 3) (x : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    -- (ii) the germs, on the free germ program
    (germsPos : Γ ⊢[PRAAx] onSchedule (scalarAt T x) (lt zero (var 0) ⟶
      wideGermInputs G' (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    (hC : Γ ⊢[PRAAx] length (inst3 G' (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x)) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (scalarAt T x) x))
      (inst3 G' (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  let e0 := stage_germ_pos (nodeSelf g s₀ c T P) G' (scalarAt T x) (scalarAt P x) x hT
  agreement_germ_of_eq _ _ _ _ e0.eqSymm
    (node_join_agreement_free g s₀ c T P G' x srcF clock
      (positive_germs_on_schedule (nodeSelf g s₀ c T P) G' (constantCap c) (contDemand g c) (scalarAt T x)
        (nextDemand g c T P x) (Syn.shift x) germsPos)
      hC₁ overlap (length_of_eq _ _ _ e0 hC) hu hv hw final room hT margin hc1)

#print axioms node_join_final_positive_free
#print axioms node_join_agreement_free
#print axioms germ_join_agreement_free

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeAgreement
