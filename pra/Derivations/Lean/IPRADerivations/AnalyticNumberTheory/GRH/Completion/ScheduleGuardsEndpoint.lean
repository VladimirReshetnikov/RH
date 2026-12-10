import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsPath
import IPRADerivations.Foundations.PowerTactics

/-!
# The endpoints of the anchored pole-sum continuation with the stage guards discharged

`AnchorMixedSchedule.scheduled_pole_sum_join_contradiction` and
`AgreementEndpointModel.anchored_pole_sum_agreement` take, at every stage `0 < t < T(x)`, the inputs
`polarSide ⋏ anchorGuards ⋏ productSide` (resp. `anchoredPathInputs`). Here they are replaced by the
separations of the centres and explicit order hypotheses on the data:

* `floor_pole_sum_agreement`: **the agreement form.** The hypotheses of
  `anchored_pole_sum_agreement` for the constants `lam = scheduleScalar κ lam0 Rk pk`
  (`lam0(x)·E_K(κ/2)^t`) and `R = Rk(x)`, with `path` and `hJ` removed and replaced by
  - `seps` (`ScheduleGuardsPath.separationPath`): the separations at the stages `0 < t < T(x)`;
  - `hJ`: `64 ≤ J`;  `hAg`: `C ≤ Ag`;  `hb`: `2(Ag+Ah) ≤ 2^b`;  `hcap`: `Ag·Ah+1 ≤ c(x)`;
  - `hR`: `1 ≤ R`;  `hΛ1`: `1 ≤ Λ`;  `h0`: `|lam0(x)| ≤ Λ`;
  - `hneg`, `hD`, `hNR`, `hDq`: `κ(x)/2 = −N/D` is a negative rational with `1 ≤ D`, `N ≤ R·D`,
    `D ≤ N·2^(pk(x))` (so `|E_K(κ/2)| ≤ 1`: `ScheduleGuardsUnit.step_constant_unit`, and the
    constants are bounded by `Λ` at every stage, with `L = 1`);
  - `hq`: `⌈log₂ Λ⌉ + k₁ + b + 5 ≤ pk(x)`, `k₁ = nodeStageOne g c T P x` the demand of the stage one;
  - `hP`: **`10·pathFloor R Λ b Ag Ah ≤ P(x)`** (`ScheduleGuardsPath.pathFloor`).
* `floor_pole_sum_join_contradiction`: **the contradiction form**, the same replacement in
  `scheduled_pole_sum_join_contradiction` (with `L = 1`, `Λ0 = Λ`; `hAg` is already a hypothesis
  there).

Not proved here (the complete list of hypotheses of `floor_pole_sum_agreement`):
(i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar`;
(ii, pole sum) `he`, `hF`, `hV`, `bnd`, `hμ`, `reach`, `hJ` (`64 ≤ J`), `reachJ`, `steps`, `hAg`;
(ii, anchor) `hR`, `hVk`, `hκ`, `reachκ`, `hAh`, `hΛ1`, `h0`, `hneg`, `hD`, `hNR`, `hDq`;
(ii, stages) `seps`; `hb`, `hcap`, `hq`, `hP`;
(ii, start) `overlap`;
(v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`, `hc1`.
`floor_pole_sum_join_contradiction` has in addition `farT`, `guardT`, `hB`, `hc`, `test`.
The program `pk` and the terms `b`, `Ag`, `Ah`, `Λ` are free: `hb`, `hAh`, `hAg`, `hq` say how large
they must be; no programs for them are fixed here. `hq` bounds `pk(x)` below by the demand of the
stage one, which depends on `P(x)`: `pk` has to be chosen after `T`, `P` and `c`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded qnegative)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open OffAxisTest (germTest)
open AnchorGermProduct (truncatedProduct)
open AnchorGermOverlap (stepConstant anchorDegree)
open ModelJoinProduct (productProgram)
open PoleSumChart (polarApart polarBounds polarCap polarChart)
open PoleSumStage (polarProgram pathSteps)
open PoleSumAnchor (anchorFamily)
open AnchorMixedScalars (scheduleScalar)
open AnchorMixedSchedule (anchored_path_of_schedule scheduled_pole_sum_join_contradiction)
open AgreementEndpointModel (anchored_pole_sum_agreement)
open ScheduleGuardsUnit (step_constant_unit)
open ScheduleGuardsPath (separationPath pathFloor scheduled_path_of_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `Λ·1^T ≤ Λ`. -/
private theorem unit_power_cap (Λ T : PTm n) : Γ ⊢[PRAAx] le (Λ*pw one T) Λ :=
  le_congr ((congrMul (.eqRefl Λ) (pw_base_one T)).eqTrans (Common.mul_one_right Λ)).eqSymm
    (.eqRefl _) (le_refl Λ)

/-- **The agreement at the last stage for the anchored pole-sum model, with the stage inputs
reduced to the separations of the centres and explicit order hypotheses.** -/
theorem floor_pole_sum_agreement (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ lam0 Rk pk : PTm 1) (ctr : PTm 2)
    (x e F Mw U V J Ag Ah b Uk Vk Λ N D : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the pole sum
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le (num 64) J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F Mw) Ag)
    -- (ii) the anchor factor
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x))
    (hVk : Γ ⊢[PRAAx] le one Vk) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) (inst1 Rk x)) Ah)
    -- (ii) the constants of the anchor factor: a negative rational rate
    (hΛ1 : Γ ⊢[PRAAx] le one Λ)
    (h0 : Γ ⊢[PRAAx] bounded (inst1 lam0 x) Λ one)
    (hneg : Γ ⊢[PRAAx] qmul (inst1 κ x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint N D))
    (hD : Γ ⊢[PRAAx] le one D) (hNR : Γ ⊢[PRAAx] le N (inst1 Rk x*D))
    (hDq : Γ ⊢[PRAAx] le D (N*pw two (inst1 pk x)))
    -- (ii) the stages: the separations and the order hypotheses
    (seps : Γ ⊢[PRAAx] separationPath rb r0 Ru Rt ctr e F (scalarAt T x) x)
    (hb : Γ ⊢[PRAAx] le (two*(Ag+Ah)) (pw two b))
    (hcap : Γ ⊢[PRAAx] le (Ag*Ah+one) (capAt c x))
    (hq : Γ ⊢[PRAAx] le (binaryLength Λ+(nodeStageOne g c T P x+(b+num 5))) (inst1 pk x))
    (hP : Γ ⊢[PRAAx] le (num 10*pathFloor (inst1 Rk x) Λ b Ag Ah) (scalarAt P x))
    -- (ii) the starting agreement: the truncated product of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 (anchorFamily κ (scheduleScalar κ lam0 Rk pk)) (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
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
      (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram)
          (anchorFamily κ (scheduleScalar κ lam0 Rk pk)))
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) := by
  have hst := step_constant_unit (inst1 κ x) N D (inst1 Rk x) (inst1 pk x) hneg hR hD hNR hDq
  have path := scheduled_path_of_floor rb r0 Ru Rt Rk pk c ctr (contSlack g c) e F Mw J Ag Ah Uk Vk Λ b
    (scalarAt T x) (scalarAt P x) x seps he hJ hAg reachκ hb hcap hP hq
  exact anchored_pole_sum_agreement g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κ ctr
    (scheduleScalar κ lam0 Rk pk) x e F Mw U V J Ag Ah b Uk Vk (inst1 Rk x) Λ srcF srcG clock
    unitAtNodes scalar he hF hV bnd hμ reach (by ipra_le! with [hJ]) reachJ steps hVk hκ reachκ hAh
    (anchored_path_of_schedule rb r0 Ru Rt κ lam0 Rk pk ctr (constantCap c) (contDemand g c) e F Mw J Ag
      Ah Uk Vk Λ one Λ b (scalarAt T x) (scalarAt P x) x hR hVk hκ reachκ hΛ1 (le_refl one) h0 hst
      (unit_power_cap Λ _) path)
    overlap hu hv hw final room hT margin hc1

/-- **The contradiction form of the node-source continuation for the anchored pole-sum model, with
the stage inputs reduced to the separations of the centres and explicit order hypotheses.** -/
theorem floor_pole_sum_join_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (phase : PTm 2) (K rb q0 r0 Ru Wu Rt Wt μ κ lam0 Rk pk : PTm 1) (ctr : PTm 2)
    (x B Q z e F Mw U V J Ag Ah b eT Uk Vk Λ N D : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the pole sum
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le (num 64) J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    -- (ii) the anchor factor
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x))
    (hVk : Γ ⊢[PRAAx] le one Vk) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) (inst1 Rk x)) Ah)
    -- (ii) the constants of the anchor factor: a negative rational rate
    (hΛ1 : Γ ⊢[PRAAx] le one Λ)
    (h0 : Γ ⊢[PRAAx] bounded (inst1 lam0 x) Λ one)
    (hneg : Γ ⊢[PRAAx] qmul (inst1 κ x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint N D))
    (hD : Γ ⊢[PRAAx] le one D) (hNR : Γ ⊢[PRAAx] le N (inst1 Rk x*D))
    (hDq : Γ ⊢[PRAAx] le D (N*pw two (inst1 pk x)))
    -- (ii) the stages: the separations and the order hypotheses
    (seps : Γ ⊢[PRAAx] separationPath rb r0 Ru Rt ctr e F (scalarAt T x) x)
    (hb : Γ ⊢[PRAAx] le (two*(Ag+Ah)) (pw two b))
    (hcap : Γ ⊢[PRAAx] le (Ag*Ah+one) (capAt c x))
    (hq : Γ ⊢[PRAAx] le (binaryLength Λ+(nodeStageOne g c T P x+(b+num 5))) (inst1 pk x))
    (hP : Γ ⊢[PRAAx] le (num 10*pathFloor (inst1 Rk x) Λ b Ag Ah) (scalarAt P x))
    -- (ii) the last stage
    (farT : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (scalarAt T x) x) e F)
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F Mw) Ag)
    (guardT : Γ ⊢[PRAAx] le
      (monus (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x+inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
        (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)*(Ag*Ah)*unit eT)
      ((one*one)*unit (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))))
    (hB : Γ ⊢[PRAAx] le (Ag*Ah+one) B)
    -- (ii) the starting agreement: the truncated product of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 (anchorFamily κ (scheduleScalar κ lam0 Rk pk)) (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    -- (iv) the phases and the off-axis test
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (test : Γ ⊢[PRAAx] germTest phase (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x) Q z B)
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
  have hst := step_constant_unit (inst1 κ x) N D (inst1 Rk x) (inst1 pk x) hneg hR hD hNR hDq
  have path := scheduled_path_of_floor rb r0 Ru Rt Rk pk c ctr (contSlack g c) e F Mw J Ag Ah Uk Vk Λ b
    (scalarAt T x) (scalarAt P x) x seps he hJ hAg reachκ hb hcap hP hq
  exact scheduled_pole_sum_join_contradiction g s₀ M c T P phase K rb q0 r0 Ru Wu Rt Wt μ κ lam0 Rk pk
    ctr x B Q z e F Mw U V J Ag Ah b eT Uk Vk Λ one Λ φ srcF srcG clock unitAtNodes scalar he hF hV bnd
    hμ reach (by ipra_le! with [hJ]) reachJ steps hR hVk hκ reachκ hAh hΛ1 (le_refl one) h0 hst
    (unit_power_cap Λ _) path farT hAg guardT hB overlap hc test hu hv hw final room hT margin hc1

#print axioms floor_pole_sum_agreement
#print axioms floor_pole_sum_join_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsEndpoint
