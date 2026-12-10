import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterTest

/-!
# The window of the last stage at a real point of the inner disk, and the agreement at the centre

## What the window polynomial is

For a weight program `f` and an argument program `a`, the polynomial
`W = buffer f a d N y` (degree `d`, window `N`, datum `y`) evaluates, at every point `ζ`, to the
node-first quadrature (`FinitePolePilotTail.buffer_as_nodes`, `node_at`):

  `W(ζ) = Σ_{i<N} f_i(y) · E_{d+1}(ζ·a_i(y))`,   `E_J(r) = Σ_{k<J} r^k/k!`

(`window_as_nodes`, `window_node`: restated here). If the weights `f_i(y)` and the arguments
`a_i(y)` are nonnegative reals on the window and `ζ` is a nonnegative real, every term is a
nonnegative real, hence so is `W(ζ)`:

* `nodes_positive_at`, `window_positive`: `positive (W(ζ))`, that is `axis (W(ζ))` (imaginary part
  zero) and `sign (fstT (W(ζ)))` (real part nonnegative). `FinitePolePilotTail.nodes_positive` is
  the case `ζ = 1`.
* `inner_point_positive`: the point `u/8 = qmul (radiusPoint 1 8) u` of the inner disk is a
  nonnegative real when `u` is; `centre_positive`, `centre_bounded`: the centre `u = 0`.
* `agreement_at_real`: from `innerAgreement W C p`: for a nonnegative real `u` with `|u| ≤ 1`,
  `|W(u/8) − C(u/8)| ≤ 2^-p` and `positive (W(u/8))`.

## The last centre of the anchored pole-sum model

Notation of `AgreementEndpointModel`: `T' = T(x)`, `P' = P(x)`, `d = degreeProgram(T',P',x)`.

* `lastWindow g s₀ c T P x`: the window polynomial `W_T` of the stage `T'` of the normalised
  node-source quadrature (weights `nodeJoinWeight (nodeNorm g s₀) g s₀ c T P`, arguments
  `nodeJoinArgument g s₀ c T P`, at the datum `(T', x)`);
* `anchoredGerm … x`: the germ `Q_T` of the stage `T'` of the anchored pole-sum model, the truncated
  product of the chart of the pole sum at the last centre and the anchor germ;
* `lastPrecision T P x = P' ∸ (d+1)`; `centrePoint = qmul (radiusPoint 1 8) qzero`, the code of
  `ζ = 0` used by `innerAgreement` (`u = 0`).

* `last_window_positive`: `positive (W_T(u/8))` for a nonnegative real `u`, from the node-source
  hypotheses (i) and `hv` alone;
* `anchored_agreement_at_real`: under the hypotheses of
  `AgreementEndpointModel.anchored_pole_sum_agreement`, for a nonnegative real `u` with `|u| ≤ 1`:
  `|W_T(u/8) − Q_T(u/8)| ≤ 2^-(P' ∸ (d+1))` and `positive (W_T(u/8))`;
* `agreement_at_centre`: the case `u = 0`:
  `|W_T(0) − Q_T(0)| ≤ 2^-(P' ∸ (d+1))` and `sign (fstT (W_T(0)))`: the two inputs `agree`, `window`
  of the real sign test `RealClusterTest.real_sign_cluster` at the last centre, with the germ value
  `Q_T(0)` in place of the model value;
* `centre_against_value`: for any value `Y` with `|Q_T(0) − Y| ≤ E/2^p`:
  `|W_T(0) − Y| ≤ (1 + E)/2^p`;
* `centre_sign_test`: `real_sign_cluster` applied to the window value `W_T(0)`, with the model
  value `C − k·(Su − St)` reached from the germ value by `link`.

Not proved here: the hypotheses of `anchored_pole_sum_agreement` (listed in
`AgreementEndpointModel`); in `centre_against_value` and `centre_sign_test` the relation `link`
between the germ value `Q_T(0)` and the value of the model at the last centre, and all the inputs
of the real sign test other than `window` and `agree`. The reduction of `W_T(0)` to `Σ_{i<N} f_i`
(that is `E_{d+1}(0) = 1`) is in `AgreementEndpointValue`, not here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointCentre

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction positive_prefix)
open GaussianPositiveRealArithmetic
  (sign positive subst_positive positive_congr positive_multiply positive_zero positive_sum positive_term
    positiveTerms subst_positiveTerms)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalExponentialTail (scalarPrefix)

open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalSyntheticBounds (natCode)
open RationalValueBounds (upper)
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
open FinitePolePilotDisk (innerAgreement inner_at)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData node_at buffer_as_nodes)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open AnchorGermProduct (truncatedProduct)
open ModelJoinProduct (productProgram)
open PoleSumChart (polarBounds polarChart)
open PoleSumStage (polarProgram pathSteps)
open PoleSumAnchor (anchorFamily anchoredPathInputs)
open AgreementEndpointNode (node_join_final_positive11)
open AgreementEndpointModel (anchored_pole_sum_agreement)
open RealClusterTest (real_sign_cluster)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The window polynomial in the node-first form -/

/-- **The window polynomial at a point** is the node-first quadrature of order `d+1`
(`FinitePolePilotTail.buffer_as_nodes`). -/
theorem window_as_nodes (weight argument : PTm 2) (d N y z : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d N y) z ≐
      GaussianRationalFiniteSum.sum (nodeBody weight argument) N (nodeData (succ d) z y) :=
  buffer_as_nodes weight argument d N y z

/-- **The contribution of the node `i`**: the weight times the truncated exponential of order `J`
of `z` times the argument (`FinitePolePilotTail.node_at`). -/
theorem window_node (weight argument : PTm 2) (i J z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (nodeBody weight argument) i (nodeData J z y) ≐
      qmul (inst2 weight i y) (scalarPrefix (qmul z (inst2 argument i y)) J) :=
  node_at weight argument i J z y

/-- At a nonnegative real point every node contribution is a nonnegative real. -/
theorem nodes_positive_at (weight argument : PTm 2) (N J z y : PTm n)
    (hz : Γ ⊢[PRAAx] positive z)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y) :
    Γ ⊢[PRAAx] positiveTerms (nodeBody weight argument) N (nodeData J z y) := by
  unfold positiveTerms
  ipra_enter [hi] with [hw, ha, hz] using [subst_positive, subst_positiveTerms, subst_nodeData]
  exact positive_congr (node_at weight argument (var 0) _ _ _).eqSymm
    (positive_multiply _ _ (positive_term weight _ _ (var 0) hw hi)
      (positive_prefix _ _ (positive_multiply _ _ hz (positive_term argument _ _ (var 0) ha hi))))

/-- **The window polynomial at a nonnegative real point is a nonnegative real**: its imaginary part
is zero and its real part is nonnegative. -/
theorem window_positive (weight argument : PTm 2) (d N y z : PTm n)
    (hz : Γ ⊢[PRAAx] positive z)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y) :
    Γ ⊢[PRAAx] positive (evaluate (buffer weight argument d N y) z) :=
  positive_congr (buffer_as_nodes weight argument d N y z).eqSymm
    (positive_sum _ _ _ (nodes_positive_at weight argument N (succ d) z y hz hw ha))

/-! ### Real points of the inner disk -/

/-- The point `u/8` of the inner disk is a nonnegative real when `u` is. -/
theorem inner_point_positive (u : PTm n) (hu : Γ ⊢[PRAAx] positive u) :
    Γ ⊢[PRAAx] positive (qmul (radiusPoint one (num 8)) u) :=
  positive_multiply _ _
    (actual_positive_fraction one (num 8) (le_of_eq_add (d := num 7) (by ipra_ring))) hu

/-- The code of `ζ = 0` in the inner disk: `u = 0`. -/
abbrev centrePoint : PTm n := qmul (radiusPoint one (num 8)) qzero

theorem centre_positive : Γ ⊢[PRAAx] positive (centrePoint : PTm n) :=
  inner_point_positive qzero positive_zero

theorem centre_bounded : Γ ⊢[PRAAx] bounded (qzero : PTm n) one one :=
  GaussianMonicResidualRadius.zero_bounded one one (le_refl one)

/-- **The agreement and the sign at a real point of the inner disk.** -/
theorem agreement_at_real (weight argument : PTm 2) (d N y C p u : PTm n)
    (agree : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d N y) C p)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hu : Γ ⊢[PRAAx] positive u) (hu1 : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx]
      distanceBounded (evaluate (buffer weight argument d N y) (qmul (radiusPoint one (num 8)) u))
        (evaluate C (qmul (radiusPoint one (num 8)) u)) one (unit p) ⋏
      positive (evaluate (buffer weight argument d N y) (qmul (radiusPoint one (num 8)) u)) :=
  .andI (inner_at _ C p u agree hu1)
    (window_positive weight argument d N y _ (inner_point_positive u hu) hw ha)

/-! ### The last stage of the node-source continuation -/

/-- **The window polynomial of the last stage** of the normalised node-source quadrature. -/
abbrev lastWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
    (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
    (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
    (pairT (scalarAt T x) x)

/-- **The germ of the last stage of the anchored pole-sum model.** -/
abbrev anchoredGerm (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (lam : PTm 3) (T P : PTm 1)
    (x : PTm n) : PTm n :=
  inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (anchorFamily κ lam))
    (scalarAt T x) (scalarAt P x) x

/-- The precision of the agreement at the last stage: `P(x) ∸ (d+1)`. -/
abbrev lastPrecision (T P : PTm 1) (x : PTm n) : PTm n :=
  monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))

/-- **The window of the last stage at a nonnegative real point of the inner disk is a nonnegative
real**, from the node-source hypotheses alone. -/
theorem last_window_positive (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (x u : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hu : Γ ⊢[PRAAx] positive u) :
    Γ ⊢[PRAAx] positive (evaluate (lastWindow g s₀ c T P x) (qmul (radiusPoint one (num 8)) u)) :=
  let pos := node_join_final_positive11 g s₀ M c T P x srcF srcG clock unitAtNodes scalar hv
  window_positive _ _ _ _ _ _ (inner_point_positive u hu) pos.andE₁ pos.andE₂

/-- **The anchored pole-sum model at a real point of the last inner disk.** Under the hypotheses of
`AgreementEndpointModel.anchored_pole_sum_agreement`, for a nonnegative real `u` with `|u| ≤ 1`:
the window value `W_T(u/8)` is within `2^-(P(x) ∸ (d+1))` of the germ value `Q_T(u/8)`, and it is a
nonnegative real. -/
theorem anchored_agreement_at_real (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (x e F Mw U V J Ag Ah b Uk Vk R Λ u : PTm n)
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
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    -- the point
    (upos : Γ ⊢[PRAAx] positive u) (ubound : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx]
      distanceBounded (evaluate (lastWindow g s₀ c T P x) (qmul (radiusPoint one (num 8)) u))
        (evaluate (anchoredGerm K rb q0 r0 Ru Wu Rt Wt μ κ ctr lam T P x) (qmul (radiusPoint one (num 8)) u))
        one (unit (lastPrecision T P x)) ⋏
      positive (evaluate (lastWindow g s₀ c T P x) (qmul (radiusPoint one (num 8)) u)) :=
  .andI
    (inner_at _ _ _ u
      (anchored_pole_sum_agreement g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κ ctr lam x e F Mw U V J Ag Ah b
        Uk Vk R Λ srcF srcG clock unitAtNodes scalar he hF hV bnd hμ reach hJ reachJ steps hVk hκ reachκ hAh
        path overlap hu hv hw final room hT margin hc1)
      ubound)
    (last_window_positive g s₀ M c T P x u srcF srcG clock unitAtNodes scalar hv upos)

/-- **The agreement at the last centre, in anchored form.** Under the hypotheses of
`AgreementEndpointModel.anchored_pole_sum_agreement`: `|W_T(0) − Q_T(0)| ≤ 2^-(P(x) ∸ (d+1))` and the
real part of `W_T(0)` is nonnegative. -/
theorem agreement_at_centre (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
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
    Γ ⊢[PRAAx]
      distanceBounded (evaluate (lastWindow g s₀ c T P x) centrePoint)
        (evaluate (anchoredGerm K rb q0 r0 Ru Wu Rt Wt μ κ ctr lam T P x) centrePoint)
        one (unit (lastPrecision T P x)) ⋏
      sign (fstT (evaluate (lastWindow g s₀ c T P x) centrePoint)) :=
  let both := anchored_agreement_at_real g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κ ctr lam x e F Mw U V J
    Ag Ah b Uk Vk R Λ qzero srcF srcG clock unitAtNodes scalar he hF hV bnd hμ reach hJ reachJ steps hVk hκ
    reachκ hAh path overlap hu hv hw final room hT margin hc1 positive_zero centre_bounded
  .andI both.andE₁ both.andE₂.andE₂

/-! ### From the germ value to another value, and the real sign test -/

/-- **From the germ value to a value `Y`**: `|W − Q| ≤ 1/2^p` and `|Q − Y| ≤ E/2^p` give
`|W − Y| ≤ (1 + E)/2^p`. -/
theorem centre_against_value (W Q Y E p : PTm n)
    (agree : Γ ⊢[PRAAx] distanceBounded W Q one (unit p))
    (link : Γ ⊢[PRAAx] distanceBounded Q Y E (unit p)) :
    Γ ⊢[PRAAx] distanceBounded W Y (one+E) (unit p) :=
  distance_triangle_same W Q Y one E (unit p) (unit_positive p) agree link

/-- **The real sign test at a window value.** A window value `W` with nonnegative real part that
agrees within `1/2^p` with a germ value `Q`, itself within `E/2^p` of the model value
`C − k·(Su − St)` (`link`), contradicts the budget of `RealClusterTest.real_sign_cluster` with
`ε = 1 + E`, `T = 2^p`. For `W = W_T(0)` and `Q = Q_T(0)` the first two hypotheses are the two
components of `agreement_at_centre`. -/
theorem centre_sign_test (W Q Su St C k E p B Bt cu cl cv G A D : PTm n) (φ : Fm PTm n)
    (agree : Γ ⊢[PRAAx] distanceBounded W Q one (unit p))
    (window : Γ ⊢[PRAAx] sign (fstT W))
    (link : Γ ⊢[PRAAx] distanceBounded Q (qsub C (qmul k (qsub Su St))) E (unit p))
    (hcv : Γ ⊢[PRAAx] le one cv)
    (regular : Γ ⊢[PRAAx] bounded C B (unit p))
    (factor : Γ ⊢[PRAAx] positive k) (factorUpper : Γ ⊢[PRAAx] bounded k cu cv)
    (factorLower : Γ ⊢[PRAAx] lower k cl cv)
    (twisted : Γ ⊢[PRAAx] bounded St Bt (unit p))
    (dominance : Γ ⊢[PRAAx] upper (natCode G) (fstT Su) A D)
    (budget : Γ ⊢[PRAAx] lt ((((one+E) + B) * cv + cu * Bt) * D + cl * A * unit p) (cl * G * (unit p * D))) :
    Γ ⊢[PRAAx] φ :=
  real_sign_cluster Su St W C k (one+E) B Bt (unit p) cu cl cv G A D φ (unit_positive p) hcv window
    (centre_against_value W Q _ E p agree link) regular factor factorUpper factorLower twisted dominance
    budget

#print axioms window_positive
#print axioms agreement_at_real
#print axioms last_window_positive
#print axioms anchored_agreement_at_real
#print axioms agreement_at_centre
#print axioms centre_sign_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointCentre
