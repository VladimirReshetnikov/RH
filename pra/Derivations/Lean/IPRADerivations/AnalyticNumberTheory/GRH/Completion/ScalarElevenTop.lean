import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinTop

/-!
# The node-source continuation with the scalar inequality at the constant eleven

`NodeJoinTop.node_join_contradiction` derives every formula from the hypotheses of the node-source
continuation with a fixed anchor; its only analytic input on the density side is the hypothesis
`scalar`: at the packed input of every node of the window `W(x)`, the scalar inequality
`NearRowsCofinal.scalarAtCutoff` (`T ≤ W + 10·U`) at the fixed order `j + 1`. The determinant branch
produces `T ≤ W + 11·U`, and that suffices for the near bound with the same conclusion
(`ScalarElevenCofinal.near_bound_of_scalar11`).

* `node_join_contradiction11`: the same theorem with `scalar` stated with
  `ScalarElevenCofinal.scalarAtCutoff11` (`T ≤ W + 11·U`). The proof is that of
  `node_join_contradiction` with `NodeJoinCap.node_density_window` replaced by
  `ScalarElevenNode.node_density_window11`.
* `guard_rows_mono`, `scalar_rows11_of_scalar_rows`: a node-wise hypothesis `guardRows g G N x`
  passes along a derivation `[G] ⊢ G'`; in particular the hypothesis `scalar` of
  `node_join_contradiction` (ten) gives the hypothesis `scalar` of `node_join_contradiction11`
  (eleven), so the eleven-version is the weaker hypothesis.

Not proved here: exactly the hypotheses of `node_join_contradiction`, with `scalar` weakened to the
eleven-version: (i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar` (`T ≤ W + 11·U` at every node of
`W(x)`, order `j + 1`); (ii) `germsPos`, `hC₁`, `overlap`, `hC`, `hcan`, `germ`; (iv) `hc`, `witness`;
(v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`, `hc1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenTop

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowAt windowProgram)
open ActualScheduleFamily (stageGrid)
open BlockNodesGuard (demand_floor)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackScheduleStage (kernelRoom)
open MomentCapsSchedule (capLength)
open ContinuationAssembly (contSlack contDemand nextDemand firstDemand)
open OneBlockJoin (joinBound)
open OneBlockNodesStage (schedule_nodes)
open WindowGuardsPole (final_large)
open DecayCapJoin (first_demand_step)
open InitialGermSelf (stage_initial stage_length)
open FreeNumeratorJoin (schedule_from_zero)
open NodeSourceWindow (fixedGrid)
open NodeJoinCap (nodeDensityBody)
open NodeJoinPole (rho_anchored_pole_contradiction)
open NodeJoinGrid (nodeExp nodeGrid node_grid_floor node_source_ready node_anchor_room node_clock_room
  node_log_clock_paid node_kernel_clock_paid node_schedule_guards node_schedule_horizon)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeSelfGerm nodeStageOne node_slack_eq node_slack_offset_eq node_zero_germ_inputs
  node_join_contradiction)
open ScalarElevenCofinal (scalarAtCutoff11 scalar11_of_scalar)
open ScalarElevenNode (node_density_window11)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A node-wise hypothesis passes along a derivation `[G] ⊢ G'` in the packed input. -/
theorem guard_rows_mono (g : Grid) (G G' : Fm PTm 1) (N x : PTm n) (imp : [G] ⊢[PRAAx] G')
    (h : Γ ⊢[PRAAx] guardRows g G N x) : Γ ⊢[PRAAx] guardRows g G' N x := by
  refine .allI (.impI ?_)
  have index : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    Prf.hyp0
  have moved := imp.subst
    (fun _ => pairT (PrimeRemainderDyadicLaplaceQuadrature.integerCutoff g (var 0) (Syn.shift x)) (Syn.shift x))
  exact (Prf.impI moved).ofNil.impE (h.allOpen.wk.impE index)

/-- **The scalar inequality with ten at the nodes gives the one with eleven.** -/
theorem scalar_rows11_of_scalar_rows (g : Grid) (S : Inputs) (t M : PTm 1) (N x : PTm n)
    (h : Γ ⊢[PRAAx] guardRows g (scalarAtCutoff S t M) N x) :
    Γ ⊢[PRAAx] guardRows g (scalarAtCutoff11 S t M) N x :=
  guard_rows_mono g _ _ N x (scalar11_of_scalar S t M Prf.hyp0) h

/-- **The node-source continuation with a fixed anchor, from `T ≤ W + 11·U` at the nodes.** Every
formula `φ` follows from the hypotheses of `NodeJoinTop.node_join_contradiction`, with the scalar
inequality at the nodes taken with the constant eleven. -/
theorem node_join_contradiction11 (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G' : PTm 3) (x B : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the germs: the stages `0 < t < T(x)`, the stage-one inputs, the stage `T(x)`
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
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (num 4) one B one)
    -- (iv) the pole test (on the normalised node-source quadrature)
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P))
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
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
    Γ ⊢[PRAAx] φ := by
  have hsx := node_source_ready g s₀ c T P x srcF hv
  have hρ := node_density_window11 (nodeGrid g s₀ c T P) s₀ M _ x srcF srcG (node_grid_floor g s₀ c T P x) clock
    unitAtNodes scalar
  have hF := demand_floor (Γ := Γ) (constantCap c) (contSlack g c) T P x
  have zero₀ := node_zero_germ_inputs g s₀ c T P G' (nodeStageOne g c T P x) x srcF clock hv hw margin hc1
    (first_demand_step g c T P x hT) hC₁ overlap
  have germs := schedule_from_zero _ (constantCap c) (contDemand g c) (scalarAt T x) (scalarAt P x) x zero₀ germsPos
  have both := schedule_nodes (nodeGrid g s₀ c T P) (nodeExp g s₀) c (scalarAt T x) (scalarAt P x) x hsx
    (node_clock_room g s₀ c T P x) (node_anchor_room g s₀ c T P x) hu hv hw (final_large g c (scalarAt P x) x final)
    (node_schedule_horizon g s₀ c T P x) (node_log_clock_paid g s₀ c T P x) (node_kernel_clock_paid g s₀ c T P x)
  have main := rho_anchored_pole_contradiction (Γ := Γ) (nodeNorm g s₀) (nodeDensityBody (nodeGrid g s₀ c T P) s₀)
    (nodeGrid g s₀ c T P) (nodeExp g s₀) phase c (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x B
    (scalarAt (joinBound g c T P) x) φ
  rw [node_slack_eq, node_slack_offset_eq] at main
  exact main hρ hF hsx germs (node_schedule_guards g s₀ c T P x hu)
    (.allI (.impI (.impI (both.allOpen.wk.wk.impE Prf.hyp1).andE₂)))
    (.allI (.impI (both.allOpen.wk.impE Prf.hyp0).andE₁))
    (node_anchor_room g s₀ c T P x) (node_clock_room g s₀ c T P x) room
    (stage_length _ _ _ G' (firstDemand g c T P x) x)
    (stage_initial _ _ _ G' (firstDemand g c T P x) x)
    hC hcan germ final hc witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenTop
