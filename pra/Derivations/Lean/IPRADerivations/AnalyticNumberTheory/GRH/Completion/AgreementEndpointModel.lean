import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointNode

/-!
# The agreement form of the node-source continuation for the anchored pole-sum model

Notation of `PoleSumFactor` and `PoleSumAnchor`: the germ program of the model is

  `Q = productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H`,

the chart of the weighted pole sum along the path of centres `ctr` times a factor family `H`,
truncated to the degree of the continuation; for the anchored model `H = anchorFamily κ lam` (the
germs of `2^(−ν)·2^(rs)`). Notation of `AgreementEndpointNode`: `T' = T(x)`, `P' = P(x)`,
`d = degreeProgram(T',P',x)`, and `W_T` the window polynomial of the stage `T'` of the normalised
node-source quadrature.

The endpoints `PoleSumFactor.pole_sum_join_contradiction` and
`PoleSumAnchor.anchored_pole_sum_join_contradiction` conclude an arbitrary formula from the off-axis
test. The first step of the reference proof (`IsPolar.landau` in `Lib/Analytic/Landau.lean`: the
transform equals its continuation right of the abscissa) is their agreement form:

* `pole_sum_agreement`: `innerAgreement W_T (Q(T',P',x)) (P' ∸ (d+1))` for a factor family `H`;
* `anchored_pole_sum_agreement`: the same for `H = anchorFamily κ lam`:
  `|W_T(u/8) − Q(T',P',x)(u/8)| ≤ 2^-(P' ∸ (d+1))` for `|u| ≤ 1`.

Each proof is the proof of the contradiction form with `ModelJoinGerms.germ_join_contradiction`
replaced by `AgreementEndpointNode.germ_join_agreement`. Of the germ of the last stage only the
length is read, and it holds by construction (`AnchorGermProduct.product_length`).

Hypotheses dropped with the test, because only the test reads them: `hc`, `test` (with `phase`,
`Q`, `z`), and every hypothesis on the last stage: `farT` (the separation of the last centre), `hAg`,
`hHT`, `wHT` (resp. `hlamT`), `guardT`, `hB` (with `B`, `eT`): they gave the canonical coefficients
and the cap `B` on `|ζ| ≤ 4` of the germ of the last stage. A consumer that needs a cap of
`Q(T',P',x)` near the last centre has `PoleSumFactor.polar_factor_final_germ`.

Not proved here (the complete list of hypotheses of `anchored_pole_sum_agreement`):
(i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar`;
(ii, pole sum) `he`, `hF`, `hV`, `bnd`, `hμ`, `reach`, `hJ`, `reachJ`, `steps`;
(ii, anchor) `hVk`, `hκ`, `reachκ`, `hAh`;
(ii, stages) `path` (`anchoredPathInputs` at the stages `0 < t < T'`);
(ii, start) `overlap`: the truncated product of the stage one against the Taylor polynomial of the
stage-zero window;
(v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`, `hc1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded)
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
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open AnchorGermProduct (truncatedProduct product_length)
open ModelJoinProduct (productProgram product_program_at product_wide_on_schedule)
open PoleSumChart (polarBounds polarChart)
open PoleSumStage (polarProgram polar_program_at pathSteps)
open PoleSumFactor (polarFactorPathInputs product_path_of_polar)
open PoleSumAnchor (anchorFamily anchoredPathInputs factor_path_of_anchored)
open AgreementEndpointNode (germ_join_agreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The agreement at the last stage with the germs of the weighted pole sum times a factor
family** (`PoleSumFactor.pole_sum_join_contradiction` without the off-axis test and without the
hypotheses on the last stage). -/
theorem pole_sum_agreement (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (H : PTm 3)
    (x e F Mw U V J Ag Ah b : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the pole sum and the factor along the path
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    (path : Γ ⊢[PRAAx] polarFactorPathInputs rb r0 Ru Rt ctr H (constantCap c) (contDemand g c) e F Mw J
      Ag Ah b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the starting agreement: the truncated product of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 H (succ zero) (nodeStageOne g c T P x) x)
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
      (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H)
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) := by
  have hC : Γ ⊢[PRAAx] length
      (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) (scalarAt T x)
        (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x) := by
    rw [product_program_at]
    exact product_length _ _ _ _ _
  have hC₁ : Γ ⊢[PRAAx] length
      (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) (succ zero)
        (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) := by
    rw [product_program_at]
    exact product_length _ _ _ _ _
  have ov : Γ ⊢[PRAAx] chartOverlap
      (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) (succ zero)
        (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two) := by
    rw [product_program_at, polar_program_at]
    exact overlap
  exact germ_join_agreement g s₀ M c T P
    (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) x srcF srcG clock
    unitAtNodes scalar
    (product_wide_on_schedule _ H (constantCap c) (contDemand g c) Ag Ah b (scalarAt T x) (scalarAt P x) x
      (product_path_of_polar K rb q0 r0 Ru Wu Rt Wt μ ctr H (constantCap c) (contDemand g c) e F Mw U V J
        Ag Ah b (scalarAt T x) (scalarAt P x) x he hF hV bnd hμ reach hJ reachJ steps path))
    hC₁ ov hC hu hv hw final room hT margin hc1

/-- **The agreement at the last stage for the anchored pole-sum model**
(`PoleSumAnchor.anchored_pole_sum_join_contradiction` without the off-axis test and without the
hypotheses on the last stage): the window polynomial of the stage `T(x)` of the normalised
node-source quadrature agrees, on the inner disk `|ζ| ≤ 1/8` and within `2^-(P(x) ∸ (d+1))`, with
the truncated product of the chart of the pole sum at the last centre and the anchor germ. -/
theorem anchored_pole_sum_agreement (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (x e F Mw U V J Ag Ah b Uk Vk R Λ : PTm n)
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
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    -- (ii) the anchor factor
    (hVk : Γ ⊢[PRAAx] le one Vk) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (R*(Vk*one)))
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) R) Ah)
    -- (ii) the stages
    (path : Γ ⊢[PRAAx] anchoredPathInputs rb r0 Ru Rt κ ctr lam (constantCap c) (contDemand g c) e F Mw J
      Ag Ah Λ b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the starting agreement: the truncated product of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 (anchorFamily κ lam) (succ zero) (nodeStageOne g c T P x) x)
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
      (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (anchorFamily κ lam))
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  pole_sum_agreement g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ ctr (anchorFamily κ lam)
    x e F Mw U V J Ag Ah b srcF srcG clock unitAtNodes scalar he hF hV bnd hμ reach hJ reachJ steps
    (factor_path_of_anchored rb r0 Ru Rt κ ctr lam (constantCap c) (contDemand g c) e F Mw J Ag Ah Λ b
      Uk Vk R (scalarAt T x) (scalarAt P x) x hVk hκ reachκ hAh path)
    overlap hu hv hw final room hT margin hc1

#print axioms pole_sum_agreement
#print axioms anchored_pole_sum_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointModel
