import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinGerms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointAnchored

/-!
# The agreement form of the node-source continuation with a fixed anchor

Notation of `NodeJoinTop`: the base grid `g`, the configuration `s₀`, the cap program `c`, the
programs `T`, `P` of the datum, the normalised node-source weights
`w̃ = nodeJoinWeight (nodeNorm g s₀) g s₀ c T P`, the node-source Taylor arguments
`a = nodeJoinArgument g s₀ c T P`, the window program
`Nw = windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)`. Write `T' = T(x)`, `P' = P(x)`,
`d = degreeProgram(T',P',x)`. The window polynomial of the last stage is

  `W_T = buffer w̃ a d (Nw(T',P',x)) (T',x)`.

The endpoints `NodeJoinTop.node_join_contradiction`, `ScalarElevenTop.node_join_contradiction11`,
`OffAxisTop.node_join_contradiction_germ` and `ModelJoinGerms.germ_join_contradiction` conclude an
arbitrary formula from a pole test. Here the same hypotheses without the test give the agreement of
`W_T` with the germ of the stage `T'` on the inner disk `|ζ| ≤ 1/8`, with error `2^-(P' ∸ (d+1))`
(the first step of `IsPolar.landau` in `Lib/Analytic/Landau.lean`: `F = Ψ` right of the abscissa):

* `node_join_agreement11`: the form of `node_join_contradiction11` (scalar inequality with the
  constant eleven), germ `nodeSelfGerm g s₀ c T P G'`. The proof is that of
  `node_join_contradiction11` with `rho_anchored_pole_contradiction` replaced by
  `AgreementEndpointAnchored.rho_anchored_agreement`. It is also the agreement form of
  `OffAxisTop.node_join_contradiction_germ`: that layer only converts the test.
* `node_join_agreement`: the form of `NodeJoinTop.node_join_contradiction` (constant ten), from the
  previous one by `ScalarElevenTop.scalar_rows11_of_scalar_rows`.
* `germ_join_agreement`: the form of `ModelJoinGerms.germ_join_contradiction`: the germ hypotheses
  and the conclusion are stated on the free germ program `G'`.
* `node_join_final_positive11`: the weights `w̃_i` and the arguments `a_i` of the window of the
  stage `T'` are nonnegative reals, from the node-source hypotheses (i) alone. The agreement does
  not need it; the sign of the window value does (`AgreementEndpointCentre`).
* `agreement_germ_of_eq`: transport of `innerAgreement` along an equality of the germ code.

Hypotheses dropped with the test: `hc`, `witness`/`test` (with `phase`, `Q`, `z`), and `hcan`, `germ`
(with the bound `B`) of the germ of the stage `T'`, which only the test reads.

Not proved here (the hypotheses of `node_join_agreement11`): (i) `srcF`, `srcG`, `clock`,
`unitAtNodes`, `scalar`; (ii) `germsPos`, `hC₁`, `overlap`, `hC`; (v) `hu`, `hv`, `hw`, `final`,
`room`, `hT`, `margin`, `hc1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointNode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianPositiveRealArithmetic (positiveTerms)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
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
open FinitePolePilotDisk (innerAgreement subst_innerAgreement)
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
open InitialGermSelf (stage_initial stage_length length_of_eq)
open FreeNumeratorJoin (schedule_from_zero)
open NodeSourceWindow (fixedGrid)
open NodeJoinCap (nodeDensityBody)
open NodeJoinPole (rho_final_positive)
open NodeJoinGrid (nodeExp nodeGrid node_grid_floor node_source_ready node_anchor_room node_clock_room
  node_log_clock_paid node_kernel_clock_paid node_schedule_guards node_schedule_horizon)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeSelf nodeSelfGerm nodeStageOne node_slack_eq node_slack_offset_eq
  node_zero_germ_inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open ScalarElevenNode (node_density_window11)
open ScalarElevenTop (scalar_rows11_of_scalar_rows)
open ModelJoinGerms (stage_germ_pos positive_germs_on_schedule)
open AgreementEndpointAnchored (rho_anchored_agreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Transport along an equality of the germ -/

/-- Agreement with a germ passes along an equality of the germ code. -/
theorem agreement_germ_of_eq (F C C' p : PTm n) (h : Γ ⊢[PRAAx] C ≐ C')
    (hc : Γ ⊢[PRAAx] innerAgreement F C' p) : Γ ⊢[PRAAx] innerAgreement F C p := by
  ipra_rw [h] using [subst_innerAgreement]
  exact hc

/-! ### The positivity of the window of the last stage -/

/-- **The weights and the arguments of the window of the last stage are nonnegative reals**, from
the node-source hypotheses (scalar inequality with the constant eleven). -/
theorem node_join_final_positive11 (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx]
      positiveTerms (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (scalarAt T x) x) ⋏
      positiveTerms (nodeJoinArgument g s₀ c T P)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (scalarAt T x) x) := by
  have hsx := node_source_ready g s₀ c T P x srcF hv
  exact rho_final_positive (Γ := Γ) (nodeNorm g s₀) (nodeDensityBody (nodeGrid g s₀ c T P) s₀)
    (nodeGrid g s₀ c T P) (nodeExp g s₀) (constantCap c) (contSlack g c) (scalarAt T x) (scalarAt P x) x
    (scalarAt (joinBound g c T P) x)
    (node_density_window11 (nodeGrid g s₀ c T P) s₀ M _ x srcF srcG (node_grid_floor g s₀ c T P x) clock
      unitAtNodes scalar)
    hsx.andE₂.andE₂.andE₁
    (demand_floor (Γ := Γ) (constantCap c) (contSlack g c) T P x)

/-! ### The agreement at the last stage -/

/-- **The agreement at the last stage of the node-source continuation with a fixed anchor**
(`ScalarElevenTop.node_join_contradiction11` and `OffAxisTop.node_join_contradiction_germ` without
the pole test): the window polynomial of the stage `T(x)` agrees with the germ
`nodeSelfGerm g s₀ c T P G'` of that stage on the inner disk. -/
theorem node_join_agreement11 (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G' : PTm 3) (x : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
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
    (node_density_window11 (nodeGrid g s₀ c T P) s₀ M _ x srcF srcG (node_grid_floor g s₀ c T P x) clock
      unitAtNodes scalar)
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

/-- **The same from the scalar inequality with the constant ten**
(`NodeJoinTop.node_join_contradiction` without the pole test). -/
theorem node_join_agreement (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G' : PTm 3) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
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
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  node_join_agreement11 g s₀ M c T P G' x srcF srcG clock unitAtNodes
    (scalar_rows11_of_scalar_rows (fixedGrid g s₀) (liftInputs s₀) (lift (blockOrder g)) M _ x scalar)
    germsPos hC₁ overlap hC hu hv hw final room hT margin hc1

/-- **The agreement at the last stage with the germ hypotheses stated on the free germ program
`G'`** (`ModelJoinGerms.germ_join_contradiction` without the pole test): the window polynomial of
the stage `T(x)` agrees with `G'(T(x), P(x), x)` on the inner disk. -/
theorem germ_join_agreement (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G' : PTm 3) (x : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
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
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) := by
  have e0 := stage_germ_pos (nodeSelf g s₀ c T P) G' (scalarAt T x) (scalarAt P x) x hT
  exact agreement_germ_of_eq _ _ _ _ e0.eqSymm
    (node_join_agreement11 g s₀ M c T P G' x srcF srcG clock unitAtNodes scalar
      (positive_germs_on_schedule (nodeSelf g s₀ c T P) G' (constantCap c) (contDemand g c) (scalarAt T x)
        (nextDemand g c T P x) (Syn.shift x) germsPos)
      hC₁ overlap (length_of_eq _ _ _ e0 hC) hu hv hw final room hT margin hc1)

#print axioms agreement_germ_of_eq
#print axioms node_join_final_positive11
#print axioms node_join_agreement11
#print axioms node_join_agreement
#print axioms germ_join_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointNode
