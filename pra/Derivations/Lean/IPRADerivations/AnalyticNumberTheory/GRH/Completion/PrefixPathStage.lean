import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrefixPathSide
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityFreeHeaded

/-!
# The headed continuation with the prefix charts as the base

Notation of `PrefixPathSide`: the base germ program is

  `G = prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram`:

at `(t, p, x)` the low prefix of the degree `degree(t,p,x)` of the chart of the long degree
`Dl(t,p,x)` of the model without partial fractions at `s = 0`, at the centre `ctr(t,x)`.
`PrefixPathSide.prefix_base_side` gives `HeadGermStage.baseSide G` at one stage from
`PrefixPathSide.prefixSide`. Here, as in `ZeroFreeModelStage` and `ZeroFreeSegmentHeaded`:

* `headedPrefixPathInputs`, `headed_prefix_path`: the same at every stage `0 < t < T` of the
  backward schedule, in the form `HeadGermStage.headedPathInputs` asked by the agreement;
* `headed_prefix_agreement`: `HeadGermAgreement.headed_agreement` for this base program (the
  analogue of `ZeroFreeModelStage.headed_zero_free_agreement`);
* `headed_prefix_agreement_free`: the same without `srcG`, `unitAtNodes`, `scalar`, `Ms`
  (`PositivityFreeHeaded.headed_agreement_free`; the analogue of
  `ZeroFreeSegmentHeaded.headed_zero_free_agreement_free`).

Against `ZeroFreeModelStage.headed_zero_free_path`: the hypotheses `1 ≤ M`, `reachJ`, `reachJ₀`,
`3F₀ ≤ A0`, `M·3F + M·3F₀ + 2·A0·AR ≤ Ag` and the parameters `A0`, `AR`, `kb` are absent; the
reaches are `(U/V)·2r ≤ e/(2F)`, `(U/V)·2r ≤ e₀/(2F₀)`; `1 ≤ Bd`, `128 ≤ r`, `J ≤ 8·r` and
`4·A ≤ Ag` are added; the stage formula is `prefixSide` (its table is in `PrefixPathSide`: the
lengths of the root lists occur only in its two lower bounds on the long degrees). The starting
`overlap` is stated with the prefix chart at the centre of the stage one.

Not proved here: every hypothesis of the three theorems (the global hypotheses of
`PrefixPathSide.prefix_base_side`, the steps `pathSteps`, the path formula
`headedPrefixPathInputs`, the starting agreement, the node source and the guards of the
continuation).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrefixPathStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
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
open AnchorGermProduct (truncatedProduct)
open ModelJoinProduct (productProgram)
open HeadGermFactor (headedTable)
open HeadGermStage (headHalf headedFactor baseSide halfSide headedPathInputs)
open HeadGermAgreement (headed_agreement)
open PositivityFreeHeaded (headed_agreement_free)
open PoleSumStage (pathSteps)
open PoleSumFactor (factorSide productSide)
open ZeroFreeModelChart (zeroFreeBounds subst_zeroFreeBounds)
open UniformCapPrefix (prefixChart)
open PrefixPathSide (prefixProgram prefix_program_at prefixSide prefix_base_side)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The positive stages of the schedule -/

/-- The inputs of the headed model, with the prefix charts as the base, at every stage `0 < t < T`
of the backward schedule. -/
def headedPrefixPathInputs (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (Dl : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (cap : PTm 2) (extra : PTm 3)
    (e F e₀ F₀ M r Bn Bd Ac J Ap Am A Ah b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    (prefixSide K rb κ r0 Ru Wu Rt Wt μ ctr Dl (demand cap extra) (Syn.shift e) (Syn.shift F)
        (Syn.shift e₀) (Syn.shift F₀) (Syn.shift M) (Syn.shift r) (Syn.shift Bn) (Syn.shift Bd)
        (Syn.shift Ac) (Syn.shift J) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      halfSide wp ap Nh cap extra (Syn.shift Ap) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      halfSide wm am Nh cap extra (Syn.shift Am) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      factorSide H (demand cap extra) (Syn.shift Ah) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      productSide cap (demand cap extra) (Syn.shift A) (Syn.shift Ah) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))

/-- **The path inputs of the headed model for the prefix charts.** `Ac` is the cap constant of the
circles (`Ac ≥ Bn/Bd + 1`, a conjunct of `prefixSide`), `Ag ≥ 4·Ac` the cap of the base program. -/
theorem headed_prefix_path (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (Dl : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (cap : PTm 2) (extra : PTm 3)
    (e F e₀ F₀ M U V r Bn Bd Ac J Ag Ap Am A Ah b T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hV : Γ ⊢[PRAAx] le one V) (hBd : Γ ⊢[PRAAx] le one Bd) (hJ : Γ ⊢[PRAAx] le two J)
    (hr : Γ ⊢[PRAAx] le (num 128) r) (hJr : Γ ⊢[PRAAx] le J (num 8*r))
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (hAg : Γ ⊢[PRAAx] le (Ac*succ one+Ac*succ one) Ag)
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr T x)
    (path : Γ ⊢[PRAAx] headedPrefixPathInputs K rb κ r0 Ru Wu Rt Wt μ ctr Dl wp ap wm am Nh H cap
      extra e F e₀ F₀ M r Bn Bd Ac J Ap Am A Ah b T P x) :
    Γ ⊢[PRAAx] headedPathInputs (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram) wp ap wm
      am Nh H cap extra Ag Ap Am A Ah b T P x := by
  unfold headedPathInputs
  ipra_enter [hlt, hpos] with [he, hF, he₀, hF₀, hV, hBd, hJ, hr, hJr, bnd, hμ, reach, reach₀, hAg]
    using [subst_bounded, subst_zeroFreeBounds, subst_inst1, PTm.subst_num]
  have h := (path.allOpen.wk.wk.impE hlt).impE hpos
  exact .andI
    (prefix_base_side K rb κ r0 Ru Wu Rt Wt μ ctr Dl (demand cap extra) (Syn.shift e) (Syn.shift F)
      (Syn.shift e₀) (Syn.shift F₀) (Syn.shift M) (Syn.shift U) (Syn.shift V) (Syn.shift r)
      (Syn.shift Bn) (Syn.shift Bd) (Syn.shift Ac) (Syn.shift J) (Syn.shift Ag) (Syn.shift b) (var 0) _
      (Syn.shift x) he hF he₀ hF₀ hV hBd hJ hr hJr bnd hμ reach reach₀ hAg
      (steps.allOpen.wk.wk.impE hlt) h.andE₁)
    h.andE₂

/-! ### The agreement -/

/-- **The agreement at the last stage for the headed model whose base is the family of the prefix
charts**: the window polynomial of the stage `T(x)` agrees, on the inner disk and within
`2^-(P(x) ∸ (d+1))`, with the truncated product of
`(prefix chart of the zero-free model at the last centre) − Hp + Hm` and the factor germ
(`HeadGermAgreement.headed_agreement` with `G = prefixProgram …`). -/
theorem headed_prefix_agreement (g : Grid) (s₀ : Inputs) (Ms c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (Dl : PTm 3) (wp ap wm am : PTm 2) (Nh : PTm 1)
    (H : PTm 3)
    (x e F e₀ F₀ M U V r Bn Bd Ac J Ag Ap Am A Ah b : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one Ms) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) Ms)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the model
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hV : Γ ⊢[PRAAx] le one V) (hBd : Γ ⊢[PRAAx] le one Bd) (hJ : Γ ⊢[PRAAx] le two J)
    (hr : Γ ⊢[PRAAx] le (num 128) r) (hJr : Γ ⊢[PRAAx] le J (num 8*r))
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (hAg : Γ ⊢[PRAAx] le (Ac*succ one+Ac*succ one) Ag)
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    -- (ii) the stages
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPrefixPathInputs K rb κ r0 Ru Wu Rt Wt μ ctr Dl wp ap wm am Nh H
      (constantCap c) (contSlack g c) e F e₀ F₀ M r Bn Bd Ac J Ap Am A Ah b (scalarAt T x)
      (scalarAt P x) x)
    -- (ii) the starting agreement
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (prefixChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
            (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
            (inst3 Dl (succ zero) (nodeStageOne g c T P x) x)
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
          (headedFactor (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram) (headHalf wp ap Nh)
            (headHalf wm am Nh)) H)
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  headed_agreement g s₀ Ms c T P (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram) wp ap wm
    am Nh H x Ag Ap Am A Ah b srcF srcG clock unitAtNodes scalar hA
    (headed_prefix_path K rb κ r0 Ru Wu Rt Wt μ ctr Dl wp ap wm am Nh H (constantCap c)
      (contSlack g c) e F e₀ F₀ M U V r Bn Bd Ac J Ag Ap Am A Ah b (scalarAt T x) (scalarAt P x) x
      he hF he₀ hF₀ hV hBd hJ hr hJr bnd hμ reach reach₀ hAg steps path)
    (by rw [prefix_program_at]; exact overlap)
    hu hv hw final room hT margin hc1

/-- **The agreement at the last stage for the prefix charts, without the scalar inequality at the
nodes** (`headed_prefix_agreement` without `srcG`, `unitAtNodes`, `scalar`, `Ms`:
`PositivityFreeHeaded.headed_agreement_free` with `G = prefixProgram …`). -/
theorem headed_prefix_agreement_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (Dl : PTm 3) (wp ap wm am : PTm 2) (Nh : PTm 1)
    (H : PTm 3)
    (x e F e₀ F₀ M U V r Bn Bd Ac J Ag Ap Am A Ah b : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    -- (ii) the model
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hV : Γ ⊢[PRAAx] le one V) (hBd : Γ ⊢[PRAAx] le one Bd) (hJ : Γ ⊢[PRAAx] le two J)
    (hr : Γ ⊢[PRAAx] le (num 128) r) (hJr : Γ ⊢[PRAAx] le J (num 8*r))
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (hAg : Γ ⊢[PRAAx] le (Ac*succ one+Ac*succ one) Ag)
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    -- (ii) the stages
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPrefixPathInputs K rb κ r0 Ru Wu Rt Wt μ ctr Dl wp ap wm am Nh H
      (constantCap c) (contSlack g c) e F e₀ F₀ M r Bn Bd Ac J Ap Am A Ah b (scalarAt T x)
      (scalarAt P x) x)
    -- (ii) the starting agreement
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (prefixChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
            (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
            (inst3 Dl (succ zero) (nodeStageOne g c T P x) x)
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
          (headedFactor (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram) (headHalf wp ap Nh)
            (headHalf wm am Nh)) H)
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  headed_agreement_free g s₀ c T P (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram) wp ap
    wm am Nh H x Ag Ap Am A Ah b srcF clock hA
    (headed_prefix_path K rb κ r0 Ru Wu Rt Wt μ ctr Dl wp ap wm am Nh H (constantCap c)
      (contSlack g c) e F e₀ F₀ M U V r Bn Bd Ac J Ag Ap Am A Ah b (scalarAt T x) (scalarAt P x) x
      he hF he₀ hF₀ hV hBd hJ hr hJr bnd hμ reach reach₀ hAg steps path)
    (by rw [prefix_program_at]; exact overlap)
    hu hv hw final room hT margin hc1

#print axioms headed_prefix_path
#print axioms headed_prefix_agreement
#print axioms headed_prefix_agreement_free

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrefixPathStage
