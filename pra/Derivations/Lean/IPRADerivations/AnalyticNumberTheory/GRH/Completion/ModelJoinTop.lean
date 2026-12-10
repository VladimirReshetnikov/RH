import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinGerms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinPath
import IPRADerivations.Foundations.PowerTactics

/-!
# The node-source continuation with the germs of the rational model

`OffAxisTop.node_join_contradiction_germ` takes the germs of the continued transform as hypotheses.
`ModelGermChart.modelChart` computes germs of the explicit rational model with no L-function input.
This module writes down the dictionary between the two and proves the endpoint with its germ
hypotheses discharged by model charts, as far as the dictionary allows.

## 1. The chart of the endpoint

Base grid `g`: kernel exponent `j_k/w`, shift `u/v'`. The stage `t ≤ T(x)` reads its germ `C_t` in
the chart variable `ζ` with

  `s = σ_t − (u/v')·ζ`,   `σ_t = j_k/w − t·u/(2v')`

(`ActualScheduleFamily.stageGrid`; the kernel grid `NodeJoinMass.nodeJoinStage` has the kernel
exponent and the shift of `g`). The path is real and runs to the LEFT: `margin` gives
`σ_0 ≥ 64u + 4`, `room` gives `σ_T ≥ 0`; the centre of the stage `t+1` is the point `ζ = 1/2` of the
chart of the stage `t`; a positive real `ζ` is left of the centre.

## 2. The function whose germs are asked

The window of the stage `t` is `Σ_i w̃_i e^(a_i ζ)` with the normalised node-source weights
`w̃_i = ρ_i·(1/n_i)·κ'_i·2^(−ν)` (`NodeJoinMass.nodeJoinWeight`), kernels and arguments measured from
the anchor `2^r b` (`AnchoredChainGrid`, module doc). With `F(s) = Σ_i ρ_i·(1/n_i)·(n_i/b)^(−s)` the
unweighted transform of the node-source density, the window of the stage `t` is

  `2^(−ν)·2^(r·s)·F(s)`   at   `s = σ_t − (u/v')·ζ`:

normalised by `2^(−ν)`, multiplied by the anchor factor `2^(rs)` (entire, zero free), and NOT
multiplied by the weight `φ·s(s − 1)`. The germs `C_t` are tied to it by `overlap` (the stage one
against the window's own Taylor polynomial of the stage zero) and through the chain of overlaps.

## 3. The germ hypotheses and their suppliers

With `k = k_(t+1)` the demand of the stage `t+1`, `p = D(t,k,x)`, `d = ⌊p/5⌋ ∸ 1`:

* `germsPos` (stages `0 < t < T`): length `d + 1` of `C_t(p)`; canonical coefficients;
  `|C_t(ζ)| ≤ c(x)` on `|ζ| ≤ 32` (denominator one, the cap `c` does not depend on the stage);
  length of `C_(t+1)(k)`; `|C_(t+1)(v/8) − C_t((4+v)/8)| ≤ 2^(−(k+2))` for `|v| ≤ 1`.
  Suppliers: `model_chart_length`, `model_chart_canonical`; `model_chart_cap` on the disk
  `ρ/S = 32` (it needs `32·|m| ≤ δ/2`, and `disk_cap_mono` for the denominator one). The change of
  centre is NOT supplied by `AgreementChainModel.mixed_overlap`: the degree of `C_(t+1)(k)` is
  `d' = ⌊k/5⌋ ∸ 1`, and `mixed_overlap` asks `A·2^(k+3) ≤ e·2^(d'+1)`, i.e. a separation
  `δ ≥ 2(N_u + N_t + M)·2^(k+3−⌊k/5⌋)`, which no path has (the model germ errors of `ModelGerm*` carry
  the factor `1/2` per degree, valid on the whole disk `|w| ≤ δ/2`). The supplier is
  `ModelJoinSharp.sharp_overlap`: the new chart is read on `|ζ| ≤ 1/8` only, where the error is
  `A/(e·J^(d'+1))` if `|m|/8 ≤ δ/J`; with `32·|m| ≤ δ/2` one may take `J = 512`
  (`ModelJoinStage.reach_small`). Assembled in `ModelJoinStage.model_wide_stage`.
* `hC₁`: the length of `C_1(k_1)`: `model_chart_length`.
* `overlap`: `|C_1(v/8) − F_0((4+v)/8)| ≤ 2^(−(k_1+2))` with `F_0` the Taylor polynomial of the
  stage-zero window. No model theorem supplies it: it is the starting agreement.
* `hC`, `hcan`, `germ` (stage `T`, demand `P`): length, canonical coefficients, `|C_T| ≤ B` on
  `|ζ| ≤ 4`: `model_chart_length`, `model_chart_canonical`, `model_chart_cap` on `ρ/S = 4`
  (`ModelJoinStage.model_final_germ`).
* (iv) `test` (a germ `Q` and a point `z`, both free): not a hypothesis on the stage germs; kept.
* (v): `final` bounds `P` below by a function of the cap `c(x)`, and `c(x) ≥ N` is needed, so `P` is
  chosen after the model constants; it gives `d(T,P) ≥ 1` (`final_degree`). `room`, `hw`, `hv` give
  the step of the path. `hT`, `hu`, `margin`, `hc1` are untouched.

## 4. The change of chart

The model lives in the coordinate `z = s + r0`; `modelChart … c m d` has its chart variable at
`z = c + m·ζ` for an arbitrary Gaussian rational step vector `m`, and the next centre `c + m/2`.
So the stage charts are the model charts with

  `c(t,x) = σ_t + r0` (`ModelJoinPath.joinCentre`),   `m = −(u/v')` (`joinScale`):

the reflection and the dilation are the step vector, no reparametrisation lemma is needed, and the
step `c(t,x) + m/2 ≐ c(t+1,x)` follows from `room` (`ModelJoinPath.join_step`).

## 5. The mismatch

`modelChart` is the germ of `ModelGermWeighted.weightedSum`, that is of `φ·s(s − 1)·Ψ(s)`. If the
continuation of `F` is the reference function `Ψ` (this is not a theorem of the tree: nothing
identifies the transform of the node-source density with `WeightedContourNode.chartModel`), the
germs asked by the endpoint are those of

  `Ω(s)·weightedSum(s + r0)`,   `Ω(s) = 2^(−ν)·2^(rs)/(φ·s(s − 1))`.

`Ω` is not a constant, so the model charts are germs of another function than the one the window
represents, and the hypothesis `overlap` of the theorems below, read with the model charts, is not
the true starting agreement. This is the exact mismatching hypothesis. Every other germ hypothesis
is discharged.

Dividing by the weight. `ModelJoinFactor.factor_join_contradiction` (which imports this module)
takes the germ program `ModelJoinProduct.productProgram (modelProgram …) H`: the model chart times
a free factor germ `H` (meant to be the germ of `Ω`), truncated to the degree `d` by
`AnchorGermProduct.truncatedProduct`. The cap and the overlap of a truncated product need the caps
of both factors on the disk of twice the radius (`|ζ| ≤ 64`), hence `64·|m| ≤ δ/2` for the model;
at the low degree `d' = ⌊k/5⌋ ∸ 1` of the next stage the truncation is paid with the full ratio of
the radii (`ModelJoinTruncation.product_overlap_sharp`; the guard of
`AnchorGermProduct.product_overlap`, with `1/2` per degree, cannot hold there).
With that program `overlap` is the true starting agreement (if the continuation of `F` is `Ψ`).
The family `H` is not constructed: the germ of `2^(rs)` is `AnchorGermTable.centredGerm` (with a
rational for `ln 2`), and the germ of `1/(s(s − 1))` is the difference of two
`ModelGermPole.poleGerm` at `r0 + 1` and `r0`.

The limit of this route. `Ω` has poles at `s = 0` and `s = 1`, and the centres are real, spaced
`u/(2v')`: a path from `σ_0 ≥ 64u + 4` to a `σ_T < 1` has a centre within `u/(4v')` of `s = 1`, where
no germ of `Ω` has a cap. So with a factor germ of `Ω` the path ends right of `1`, and the test
point (real part `σ_T − u/v'`) is right of `1` as well. The product `Ω·weightedSum` itself is
regular at `s = 1` exactly when `weightedSum(1 + r0) = 0`, i.e. `κ = ((Σ_t − Σ_u)(1) − 1)/φ` (the
choice `κ = G(1)` of the reference, a rational of the root lists). To cross `s = 1` its germ has to
be computed as a whole, from the divided difference
`weightedSum(z)/(z − z_1) = Σ_u −1/((z_1 − r)(z − r)) + Σ_t 1/((z_1 − r)(z − r)) + slope
− residue/((z_1 − rb)(z − rb))`, `z_1 = 1 + r0`: a root sum with the weights `1/(z_1 − r)`. The tree
has germs of root sums with unit weights only (`ModelGermRootSum.rootSumGerm`); a germ of a
weighted root sum is the missing supply lemma.

## 6. Results

* `final_degree`: `10 ≤ P` gives `1 ≤ ⌊P/5⌋ ∸ 1`.
* `model_join_contradiction`: every formula follows from the hypotheses of
  `node_join_contradiction_germ` with the germ program
  `modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram` (a free path `ctr`, a free step vector `m`),
  with `germsPos`, `hC₁`, `hC`, `hcan`, `germ` replaced by hypotheses on the path.
* `model_join_contradiction_path`: the same on the path of the continuation,
  `ctr = joinCentre g r0`, `m = joinScale g`, with the step and `|m| ≤ u/v'` discharged.

Not proved here (the complete list of hypotheses of `model_join_contradiction_path`):
(i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar`, unchanged;
(ii, model) `he`, `hF` (`1 ≤ e, F`: the separation is `δ = e/F`); `hres` (`|residue| ≤ Mr`);
`reach` (`(u/v')·32 ≤ e/(2F)`); `path`: at every stage `0 < t < T` the separations `e/F` of
`σ_t + r0` and `σ_(t+1) + r0` from every entry of `Ru`, `Rt` and from `rb`, the cap `L` of the
polynomial part about `σ_t + r0`, `N ≤ c(x)`, and for the degrees `d` of `(t, D(t,k,x))` and `d'` of
`(t+1, k)`: `1 ≤ d`, `A·2^(k+3) ≤ e·2^(d+1)`, `1 ≤ d'`, `A·2^(k+3) ≤ e·J^(d'+1)`; `hJ` (`2 ≤ J`) and
`reachJ` (`(u/v')·(1/8) ≤ e/(J·F)`; both hold for `J = 512` by `ModelJoinStage.two_le_small`,
`reach_small`); at the last centre `farT` (the separations), `capPT` (the cap `LT` of the
polynomial part) and `hB` (`N ≤ B·e`). Whether the degree relations follow from the schedule
(`d + 1 = 2(4·tail + k + slack)`, `d' + 1 = ⌊k/5⌋`) has not been derived;
(ii, start) `overlap`: the model chart of the stage one against the Taylor polynomial of the
stage-zero window (see section 5);
(iv) `hc`, `test`; (v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`, `hc1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinTop

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram degree_at)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open OffAxisTest (germTest)
open ChartDictionaryAffine (centreCap)
open WeightedContourTables (polyTable)
open WeightedContourNode (residue)
open ModelGermChart (modelChart model_chart_length)
open AgreementChainModel (centreApart modelCap modelProgram model_program_at)
open ModelJoinGerms (germ_join_contradiction)
open ModelJoinStage (widePathInputs model_wide_on_schedule model_final_germ)
open ModelJoinPath (joinCentre joinScale join_scale_bound joinPathInputs wide_path_of_join)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A final demand `P ≥ 10` gives a germ of degree at least one. -/
theorem final_degree (T P x : PTm n) (hP : Γ ⊢[PRAAx] le (num 10) P) :
    Γ ⊢[PRAAx] le one (inst3 degreeProgram T P x) := by
  rw [degree_at]
  have five : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := .eqRefl _
  have q2 : Γ ⊢[PRAAx] le two (quo P (num 5)) := Division.le_quo_of_mul_le five (by ipra_le!)
  have split : Γ ⊢[PRAAx] quo P (num 5) ≐ succ (succ (monus (quo P (num 5)) two)) :=
    (eq_add_of_le q2).eqTrans (by ipra_ring)
  exact le_congr (.eqRefl _) ((congrPred split).eqTrans (pred_succ _)).eqSymm (Common.one_le_succ _)

/-- **The node-source continuation with the germs of the rational model along a path.** The
hypotheses of `OffAxisTop.node_join_contradiction_germ` for the germ program
`modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram`, with `germsPos`, `hC₁`, `hC`, `hcan`, `germ`
replaced by the hypotheses on the path of centres `ctr(t,x)` with the step vector `m(x)`. -/
theorem model_join_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (K rb κ f r0 Ru Rt m : PTm 1) (ctr : PTm 2) (x B Q z e F Mr L LT U V J : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the model along the path
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) Mr one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 32*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (path : Γ ⊢[PRAAx] widePathInputs K rb κ f r0 Ru Rt m ctr (constantCap c) (contDemand g c) e F Mr L J
      (scalarAt T x) (scalarAt P x) x)
    (farT : Γ ⊢[PRAAx] centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr (scalarAt T x) x) e F)
    (capPT : Γ ⊢[PRAAx] centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x))
      (inst2 ctr (scalarAt T x) x) e (two*F) LT one)
    (hB : Γ ⊢[PRAAx] le (modelCap (inst1 Ru x) (inst1 Rt x) e F Mr LT) (B*e))
    -- (ii) the starting agreement: the model chart of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
        (inst2 ctr (succ zero) x) (inst1 m x) (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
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
  have hP10 : Γ ⊢[PRAAx] le (num 10) (scalarAt P x) := by ipra_le! with [final]
  have fin := model_final_germ K rb κ f r0 Ru Rt m ctr e F Mr LT U V B (scalarAt T x) (scalarAt P x) x
    he hF hV hres hm reach farT capPT (final_degree _ _ _ hP10) hB
  have hC₁ : Γ ⊢[PRAAx] length
      (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) (succ zero) (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) := by
    rw [model_program_at]
    exact model_chart_length _ _ _ _ _ _ _ _ _ _
  have ov : Γ ⊢[PRAAx] chartOverlap
      (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) (succ zero) (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two) := by
    rw [model_program_at]
    exact overlap
  exact germ_join_contradiction g s₀ M c T P phase (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram)
    x B Q z φ srcF srcG clock unitAtNodes scalar
    (model_wide_on_schedule K rb κ f r0 Ru Rt m ctr (constantCap c) (contDemand g c) (scalarAt T x)
      (scalarAt P x) x e F Mr L U V J he hF hV hres hm reach hJ reachJ path)
    hC₁ ov fin.andE₁ fin.andE₂.andE₁ fin.andE₂.andE₂ hc test hu hv hw final room hT margin hc1

/-- **The node-source continuation with the germs of the rational model on its own stage path.**
`model_join_contradiction` for the centres `σ_t + r0` and the step vector `−(u/v')` of the stage
charts of `g`: the step of the path and the bound of the step vector are discharged from `room`,
`hw`, `hv`; the separation `δ = e/F` satisfies `(u/v')·32 ≤ δ/2`. -/
theorem model_join_contradiction_path (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (K rb κ f r0 Ru Rt : PTm 1) (x B Q z e F Mr L LT J : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the model along the stage path
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) Mr one)
    (reach : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator x*num 32*(two*F)) (e*(scalarAt g.shiftDenominator x*one)))
    (hJ : Γ ⊢[PRAAx] le two J)
    (reachJ : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator x*(J*F)) (e*(scalarAt g.shiftDenominator x*num 8)))
    (path : Γ ⊢[PRAAx] joinPathInputs g K rb κ f r0 Ru Rt (constantCap c) (contDemand g c) e F Mr L J
      (scalarAt T x) (scalarAt P x) x)
    (farT : Γ ⊢[PRAAx] centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x)
      (inst2 (joinCentre g r0) (scalarAt T x) x) e F)
    (capPT : Γ ⊢[PRAAx] centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x))
      (inst2 (joinCentre g r0) (scalarAt T x) x) e (two*F) LT one)
    (hB : Γ ⊢[PRAAx] le (modelCap (inst1 Ru x) (inst1 Rt x) e F Mr LT) (B*e))
    -- (ii) the starting agreement: the model chart of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
        (inst2 (joinCentre g r0) (succ zero) x) (inst1 (joinScale g) x)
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
    Γ ⊢[PRAAx] φ :=
  model_join_contradiction g s₀ M c T P phase K rb κ f r0 Ru Rt (joinScale g) (joinCentre g r0) x B Q z
    e F Mr L LT (scalarAt g.shiftNumerator x) (scalarAt g.shiftDenominator x) J φ srcF srcG clock
    unitAtNodes scalar he hF hv hres (join_scale_bound g x hv) reach hJ reachJ
    (wide_path_of_join g K rb κ f r0 Ru Rt (constantCap c) (contDemand g c) e F Mr L J (scalarAt T x)
      (scalarAt P x) x hw hv room path)
    farT capPT hB overlap hc test hu hv hw final room hT margin hc1

#print axioms final_degree
#print axioms model_join_contradiction
#print axioms model_join_contradiction_path

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinTop
