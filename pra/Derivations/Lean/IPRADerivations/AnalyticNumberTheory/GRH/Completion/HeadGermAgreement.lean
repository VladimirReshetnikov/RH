import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointModel

/-!
# The agreement form of the node-source continuation for the headed model

Notation of `HeadGermStage`: the model program is

  `Q = productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H`,

the truncated product of `G − Hp + Hm` and a factor family `H`, in the degree of the continuation.
Notation of `AgreementEndpointNode`: `T' = T(x)`, `P' = P(x)`, `d = degreeProgram(T',P',x)`, `W_T`
the window polynomial of the stage `T'` of the normalised node-source quadrature,
`k₁ = nodeStageOne g c T P x` the demand of the stage one, `d₁ = degreeProgram(1,k₁,x)`.

* `headed_agreement`: **`innerAgreement W_T (Q(T',P',x)) (P' ∸ (d+1))`** for an arbitrary germ
  program `G`, two arbitrary halves and an arbitrary factor family `H`:
  `AgreementEndpointNode.germ_join_agreement` with the germ inputs of the positive stages supplied
  by `HeadGermStage.headed_wide_on_schedule` and the two lengths by
  `AnchorGermProduct.product_length`. The hypothesis `overlap` is stated on the tables of the stage
  one: the truncated product of `G(1,k₁,x) − Hp + Hm` (the halves at the datum `(1,x)`, degree `d₁`)
  and `H(1,k₁,x)` against the Taylor polynomial of the stage-zero window.
* `polar_base_side`: the inputs `HeadGermStage.baseSide` of the charts of the pole sum
  (`PoleSumStage.polarProgram`) at one stage from `PoleSumFactor.polarSide` at the parameter `b+1`
  (one more bit in the two degree relations) and the global hypotheses of the pole sum;
* `headedPolarPathInputs`, `headed_polar_path`: the same on the schedule;
* `headed_pole_sum_agreement`: **the agreement for `G` the charts of the pole sum**: the window
  polynomial of the last stage agrees on the inner disk with the truncated product of
  `(chart of Ψ at the last centre) − Hp + Hm` and the factor germ.

Not proved here (the complete list of hypotheses of `headed_pole_sum_agreement`):
(i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar`, unchanged;
(ii, pole sum) `he`, `hF`, `hV`, `bnd`, `hμ`, `reach`, `hJ`, `reachJ`, `steps`, unchanged;
(ii, caps) `hA`: `Ag + (Am + Ap) ≤ A`;
(ii, stages) `path` (`headedPolarPathInputs`: at every stage `0 < t < T'`, `polarSide` at `b+1`, the
two `halfSide`, `factorSide` of `H`, `productSide` with the cap `A`);
(ii, start) `overlap`: the true starting agreement (see `HeadGermStart`);
(v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`, `hc1`, unchanged.
For the anchor family `H = PoleSumAnchor.anchorFamily κ lam` the component `factorSide` is supplied
by `PoleSumAnchor.factor_side_of_anchor`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded subst_bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (demand degreeProgram)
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
open ContinuationAssembly (contDemand contSlack)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open AnchorGermProduct (truncatedProduct product_length)
open ModelJoinProduct (productProgram product_program_at)
open PoleSumChart (polarBounds subst_polarBounds polarChart polar_chart_length polar_overlap)
open PoleSumStage (polarProgram polar_program_at polar_radius_cap pathSteps)
open PoleSumFactor (polarSide factorSide productSide reach_chain)
open AgreementEndpointNode (germ_join_agreement)
open HeadGermFactor (headedTable overlap_precision)
open HeadGermStage (headHalf head_half_at headedFactor headed_factor_at baseSide halfSide headedPathInputs
  headed_wide_on_schedule)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The agreement for an arbitrary base germ program -/

/-- **The agreement at the last stage with the headed model program** `(G − Hp + Hm)·H`. -/
theorem headed_agreement (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G : PTm 3) (wp ap wm am : PTm 2)
    (Nh : PTm 1) (H : PTm 3) (x Ag Ap Am A Ah b : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the stages
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs G wp ap wm am Nh H (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    -- (ii) the starting agreement: the headed product of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable (inst3 G (succ zero) (nodeStageOne g c T P x) x)
          (buffer wp ap (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (buffer wm am (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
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
      (inst3 (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H)
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) := by
  have hC : Γ ⊢[PRAAx] length
      (inst3 (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H) (scalarAt T x)
        (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x) := by
    rw [product_program_at]
    exact product_length _ _ _ _ _
  have hC₁ : Γ ⊢[PRAAx] length
      (inst3 (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H) (succ zero)
        (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) := by
    rw [product_program_at]
    exact product_length _ _ _ _ _
  have ov : Γ ⊢[PRAAx] chartOverlap
      (inst3 (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H) (succ zero)
        (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two) := by
    rw [product_program_at, headed_factor_at, head_half_at, head_half_at]
    exact overlap
  exact germ_join_agreement g s₀ M c T P
    (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H) x srcF srcG clock
    unitAtNodes scalar
    (headed_wide_on_schedule G wp ap wm am Nh H (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x hA path)
    hC₁ ov hC hu hv hw final room hT margin hc1

/-! ### The charts of the pole sum as the base germ program -/

/-- **The base inputs of the charts of the pole sum at one stage**, from `polarSide` at the
parameter `b+1`. -/
theorem polar_base_side (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (D : PR 3)
    (e F Mw U V J Ag b t k x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (hstep : Γ ⊢[PRAAx] qadd (inst2 ctr t x) (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐
      inst2 ctr (succ t) x)
    (mdl : Γ ⊢[PRAAx] polarSide rb r0 Ru Rt ctr D e F Mw J Ag (succ b) t k x) :
    Γ ⊢[PRAAx] baseSide (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) D Ag b t k x := by
  have far := mdl.andE₁
  have far' := mdl.andE₂.andE₁
  have hAg := mdl.andE₂.andE₂.andE₁
  have prec := mdl.andE₂.andE₂.andE₂.andE₁
  have prec' := mdl.andE₂.andE₂.andE₂.andE₂
  unfold baseSide
  simp only [polar_program_at]
  exact .andI (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
    (.andI (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
      (.andI (polar_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F Mw U V (num 64) Ag he hF hV far bnd hμ reach hAg)
        (.andI (polar_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F Mw U V (num 64) Ag he hF hV far' bnd hμ reach hAg)
          (overlap_precision _ _ (succ (k+two)+succ b) _ (by ipra_ring)
            (polar_overlap _ _ _ _ _ _ _ _ _ _ _ _ _ e F Mw U V J (succ (k+two)+succ b) he hF hJ hV far far'
              bnd hstep hμ (reach_chain U V e F reach) reachJ prec prec')))))

/-- The inputs of the headed pole-sum model at every stage `0 < t < T` of the backward schedule:
`polarSide` at the parameter `b+1`, the two halves, the factor family, the product. -/
def headedPolarPathInputs (rb r0 Ru Rt : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh : PTm 1)
    (H : PTm 3) (cap : PTm 2) (extra : PTm 3) (e F Mw J Ag Ap Am A Ah b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    (polarSide rb r0 Ru Rt ctr (demand cap extra) (Syn.shift e) (Syn.shift F) (Syn.shift Mw) (Syn.shift J)
        (Syn.shift Ag) (succ (Syn.shift b)) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      halfSide wp ap Nh cap extra (Syn.shift Ap) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      halfSide wm am Nh cap extra (Syn.shift Am) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      factorSide H (demand cap extra) (Syn.shift Ah) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      productSide cap (demand cap extra) (Syn.shift A) (Syn.shift Ah) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))

/-- **The path inputs of the headed model for the charts of the pole sum.** -/
theorem headed_polar_path (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2)
    (Nh : PTm 1) (H : PTm 3) (cap : PTm 2) (extra : PTm 3)
    (e F Mw U V J Ag Ap Am A Ah b T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr T x)
    (path : Γ ⊢[PRAAx] headedPolarPathInputs rb r0 Ru Rt ctr wp ap wm am Nh H cap extra e F Mw J
      Ag Ap Am A Ah b T P x) :
    Γ ⊢[PRAAx] headedPathInputs (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) wp ap wm am Nh H
      cap extra Ag Ap Am A Ah b T P x := by
  unfold headedPathInputs
  ipra_enter [hlt, hpos] with [he, hF, hV, bnd, hμ, reach, hJ, reachJ] using [subst_bounded,
    subst_polarBounds, subst_inst1, PTm.subst_num]
  have h := (path.allOpen.wk.wk.impE hlt).impE hpos
  exact .andI
    (polar_base_side K rb q0 r0 Ru Wu Rt Wt μ ctr (demand cap extra) (Syn.shift e) (Syn.shift F)
      (Syn.shift Mw) (Syn.shift U) (Syn.shift V) (Syn.shift J) (Syn.shift Ag) (Syn.shift b) (var 0) _
      (Syn.shift x) he hF hV bnd hμ reach hJ reachJ (steps.allOpen.wk.wk.impE hlt) h.andE₁)
    h.andE₂

/-- **The agreement at the last stage for the headed pole-sum model**: the window polynomial of the
stage `T(x)` agrees, on the inner disk and within `2^-(P(x) ∸ (d+1))`, with the truncated product of
`(chart of the pole sum at the last centre) − Hp + Hm` and the factor germ. -/
theorem headed_pole_sum_agreement (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3)
    (x e F Mw U V J Ag Ap Am A Ah b : PTm n)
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
    -- (ii) the stages
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPolarPathInputs rb r0 Ru Rt ctr wp ap wm am Nh H (constantCap c)
      (contSlack g c) e F Mw J Ag Ap Am A Ah b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the starting agreement
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
            (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
          (buffer wp ap (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (buffer wm am (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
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
      (inst3 (productProgram
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (headHalf wp ap Nh)
            (headHalf wm am Nh)) H)
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  headed_agreement g s₀ M c T P (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) wp ap wm am Nh H
    x Ag Ap Am A Ah b srcF srcG clock unitAtNodes scalar hA
    (headed_polar_path K rb q0 r0 Ru Wu Rt Wt μ ctr wp ap wm am Nh H (constantCap c) (contSlack g c)
      e F Mw U V J Ag Ap Am A Ah b (scalarAt T x) (scalarAt P x) x he hF hV bnd hμ reach hJ reachJ steps path)
    (by rw [polar_program_at]; exact overlap)
    hu hv hw final room hT margin hc1

#print axioms headed_agreement
#print axioms polar_base_side
#print axioms headed_pole_sum_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermAgreement
