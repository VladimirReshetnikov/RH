import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentContinuationJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeSegmentCentre

/-!
# The continuations that end at the mesh points, for the model without partial fractions at `s = 0`

Notation of `SegmentContinuationJoin` and `PositivityFreeSegment` (the datum `x` of the
continuation, the datum `y` of the mesh, the mesh index `i`, `d = lastDegree T P x`, `S = Sm(y)`,
the constant `segmentNum/segmentDen`, `datumList`, `datumCentre`, `schema_mono`) and of
`ZeroFreeSegmentCentre`. The chain of `PositivityFreeSegment` (no `srcG`, `unitAtNodes`, `scalar`,
no program `M`) is restated for the base germ program

    `segmentProgram K rb f r0 Ru Rt μ ctr =`
    `  zeroFreeProgram K rb (kappaProgram f r0 Ru Rt) r0 Ru (untwistedWeights f r0 Ru) Rt`
    `    (twistedWeights f r0 Rt) μ ctr degreeProgram`,

the charts of `K/(z − rb) + κ/(z − r0) + (1/(z − r0))·(Σ_t Wt_i/(z − Rt_i) + Σ_u Wu_i/(z − Ru_i))`
with `κ = logMean f Σ_u(r1) Σ_t(r1)`, `Wu = reducedList (−1/f) r0 Ru`, `Wt = reducedList (1/f) r0 Rt`
(`r1 = chartOne r0`). **The number `f` is here a program of the datum** (`f(x) = inst1 f x`; in
`PositivityFreeSegment` it is a term of the stage), so that `κ`, `Wu`, `Wt` are programs of the datum
determined by `f`, `r0`, `Ru`, `Rt`; they are no longer parameters.

## Results

* `kappaProgram`, `untwistedWeights`, `twistedWeights`, `segmentProgram`, with `kappa_program_at`,
  `untwisted_weights_at`, `twisted_weights_at`;
* `zero_free_combined_centre_paid`: the analogue of
  `PositivityFreeSegment.combined_centre_paid_free` for arbitrary programs `κ`, `Wu`, `Wt`
  (`ZeroFreeSegmentCentre.zero_free_combined_centre_upper_of_lower` with the constant
  `segmentNum/segmentDen` of `SegmentContinuationJoin`), under the payments

      (p1) `headedErrorNum T P x Af AhT·ld ≤ headedErrorDen T P x·ll`,
      (p2) `centreNum Ru(x) Rt(x) e F A₀ B₀ Mw ≤ e·A₀·J^(d+1)`,

  `hratio : S ≤ N₁·gm` and `hBm`;
* `zeroFreeStage`: the hypotheses of one continuation, as one formula (79 conjuncts, tabulated
  below);
* `zero_free_stage_point`: at one datum, the stage and `i ≤ Nm` give the two identifications, the
  one-sided bound with the constant `segmentNum/segmentDen` and the bound of the twisted root sum;
* `model_stage_of_zero_free`, `zeroFreeSchema`, `model_schema_of_zero_free`: the counterparts of
  `model_stage_of_continuation_free`, `continuationSchemaFree`,
  `model_schema_of_continuation_free`;
* `real_segment_margin_zero_free`: **the conclusion of
  `PositivityFreeSegment.real_segment_margin_continuation_free`, verbatim, from `zeroFreeSchema`**;
  every other hypothesis is that of the original, unchanged.

## What is produced inside `zero_free_stage_point` instead of assumed

* `bnd : zeroFreeBounds K(x) κ(x) Ru(x) Wu(x) Rt(x) Wt(x) Mw`, by
  `ZeroFreeSegmentCentre.zero_free_bounds_of_lower` (`ZeroFreeModelCentre.zero_free_bounds_of_apart`
  with `A = fv`) from `hK`, `hκb`, `lf`, `farU1`, `farT1` and the three guards `hKM`, `hκM`, `hfM`;
* `hWu`, `hWt` (`reducedFrom`), by `ZeroFreeModelWeights.reduced_list_from` for the two programs of
  the weights;
* `hκ` (`κ(x) ≐ logMean f(x) Σ_u(r1) Σ_t(r1)`), by reflexivity for `kappaProgram`;
* `far0` at the last centre (`|ctr(T, x) − r0(x)| ≥ A₀/B₀`) and `1 ≤ e₀`, `1 ≤ F₀` there, by
  `ExplicitPartMesh.mesh_real_point` from `hctr`, `hr0`, `cut`, `hgap`, `i ≤ Nm` (in
  `ZeroFreeSegmentCentre`); the separation `e₀/F₀` of the stage is that of the centres of the path
  (inside `path`), not of the last centre;
* `path` in the form `HeadGermStage.headedPathInputs` of the base program (lengths, caps on
  `|ζ| ≤ 64` and changes of centre of the base charts at every stage), by
  `ZeroFreeModelStage.headed_zero_free_path` from the conjunct `path`
  (`headedZeroFreePathInputs`: separations and numeric relations) and the conjuncts `he`, `hF`,
  `he₀`, `hF₀`, `hV`, `hM`, `hJ`, `hμ`, `reach`, `reach₀`, `reachJ`, `reachJ₀`, `hAz`, `hAg`,
  `steps`.

## The conjuncts of `zeroFreeStage`

Labels: *guard* = a guard or a parameter relation that a choice of free fields satisfies (with its
direction); *assembly* = a statement with an existing producer or of the kind the existing lemmas
produce; *separation* = a distance of roots or of the last centre from a point other than the
twisted data; *deep input*; *new relation* = a relation asked by the inner truncated product of the
model (`ZeroFreeModelChart.zero_free_radius_cap`, `zero_free_overlap`); the corresponding lemma of
the model with partial fractions at `s = 0`, `HeadGermAgreement.headed_polar_path`, has the reach at
64 for `(e, F)` only and none of the others. `(+)` marks the conjuncts that `continuationStageFree`
does not have.

| # | name | conjunct | label | direction / producer |
|---|---|---|---|---|
| 1 | `srcF` | `source (leftModulus x) (twist x)`: `1 ≤ q`, the twist an odd prime coprime to `q` | guard | lower bound, primality, parity, coprimality |
| 2 | `clock` | `gridClock(x) ≤ logMin(x)` | guard | lower bound on `logMin` |
| 3 | `hA` | `Ag + (Am + Ap) ≤ A` | guard | lower bound on `A` |
| 4 | `path` | `headedZeroFreePathInputs …`: at every stage `0 < t < T(x)` the side `zeroFreeSide` of the base charts and the sides of the two halves, of the factor and of the product | deep input | see the second table |
| 5 | `he₀` (+) | `1 ≤ e₀` | guard | lower bound |
| 6 | `hF₀` (+) | `1 ≤ F₀` | guard | lower bound |
| 7 | `hV` (+) | `1 ≤ V` | guard | lower bound |
| 8 | `hM` (+) | `1 ≤ Mw` | new relation | lower bound on `Mw` |
| 9 | `hμ` (+) | `|μ(x)| ≤ U/V` | guard | lower bound on `U/V` |
| 10 | `reach` (+) | `(U/V)·128 ≤ e/(2F)`: the reach at 128 for `(e, F)` | new relation | upper bound on `U/V` (lower bound on `e/F`) |
| 11 | `reach₀` (+) | `(U/V)·128 ≤ e₀/(2F₀)`: the reach at 128 for `(e₀, F₀)` | new relation | upper bound on `U/V` (lower bound on `e₀/F₀`) |
| 12 | `reachJ` (+) | `(U/V)·(1/8) ≤ e/(J·F)` | guard | upper bound on `J` |
| 13 | `reachJ₀` (+) | `(U/V)·(1/8) ≤ e₀/(J·F₀)` | guard | upper bound on `J` |
| 14 | `hAz` (+) | `3F₀ ≤ Az` (`Az` is the cap of the chart of `1/(z − r0)`; `A0` in `ZeroFreeModelStage`) | new relation | lower bound on `Az` |
| 15 | `hAg` (+) | `Mw·3F + Mw·3F₀ + 2·Az·AR ≤ Ag` | guard | lower bound on `Ag` |
| 16 | `steps` (+) | `pathSteps μ ctr T(x) x`: `ctr(t, x) + μ(x)/2 ≐ ctr(t+1, x)` for `t < T(x)` | assembly | `PoleSumStage.join_steps`, `VerticalAgreementMesh.vert_path_steps` for their paths |
| 17 | `overlap` | the starting agreement: the headed product of the stage one (base chart `zeroFreeChart`) against the stage-zero window | deep input | the start |
| 18 | `hu` | `1 ≤ shiftNumerator` | guard | lower bound |
| 19 | `hv` | `1 ≤ shiftDenominator` | guard | lower bound |
| 20 | `hw` | `1 ≤ kernelDenominator` | guard | lower bound |
| 21 | `final` | `5·(52 + 4·lengthSum + slackOffset) ≤ P(x)` | guard | lower bound on `P` |
| 22 | `room` | `kernelRoom g T(x) x`: `T·u·w ≤ j_k·2v` | guard | lower bound on `kernelNumerator` |
| 23 | `hT` | `0 < T(x)` | guard | lower bound on `T` |
| 24 | `margin` | `2·(32u + 2)·w ≤ j_k` | guard | lower bound on `kernelNumerator` |
| 25 | `hc1` | `1 ≤ constantCap c (0, x)` | guard | lower bound on `c` |
| 26 | `hR` | `2 ≤ R` | guard | lower bound on `R` |
| 27 | `capFT` | `diskCap (headedTable (zeroFreeProgram … at (T, P, x)) …) R 1 Af 1` | assembly | cap of the headed table at the last stage |
| 28 | `capHT` | `diskCap (anchorFamily … at (T, P, x)) R 1 AhT 1` | assembly | cap of the anchor family at the last stage |
| 29 | `hExt` | `blockFloor(x) + 1 ≤ externalCutoff(x)` | guard | lower bound on `externalCutoff` |
| 30 | `kcap` | `kernelCap` of the head nodes at the last stage: `|κ_i| ≤ Kc` | assembly | `HeadCapRows.head_kernel_cap` with `Kc = 4` from the kernel guard of the head nodes |
| 31 | `hneg` | `κa(x)/2 ≐ −Ak/Bk` | guard | equation (defines the rate `Ak/Bk`) |
| 32 | `hRk` | `1 ≤ Rk(x)` | guard | lower bound |
| 33 | `hBk` | `1 ≤ Bk` | guard | lower bound |
| 34 | `hrate` | `Ak ≤ Rk(x)·Bk` | guard | lower bound on `Rk` |
| 35 | `hp` | `1 ≤ pk(x)` | guard | lower bound |
| 36 | `lam0Pos` | `lam0(x)` is a nonnegative real | guard | sign of a free scalar |
| 37 | `hll` | `1 ≤ ll` | guard | lower bound |
| 38 | `hld` | `1 ≤ ld` | guard | lower bound |
| 39 | `lamLower` | `|scheduleScalar … at (T, P, x)| ≥ ll/ld` | assembly | `AnchorScalarLower.last_anchor_lower(_half)` |
| 40 | `he` | `1 ≤ e` | guard | lower bound |
| 41 | `hF` | `1 ≤ F` | guard | lower bound |
| 42 | `hJ` | `2 ≤ J` | guard | lower bound on `J` |
| 43 | `hcan` | `canonical (ctr(T, x))` | assembly | canonicity of the mesh point |
| 44 | `far` | `polarApart` of the last centre: distance `e/F` from the roots of both lists, from `rb(x)` and from `r0(x)` | deep input | separation; its twisted part is the twist choice |
| 45 | `hKM` (+) | `Kn ≤ Mw·Kd` | guard | lower bound on `Mw` |
| 46 | `hκM` (+) | `kn ≤ Mw·kd` | guard | lower bound on `Mw` |
| 47 | `hfM` (+) | `fv·F ≤ Mw·e` | guard | lower bound on `Mw` |
| 48 | `farU1` | `factorsApart Ru(x) (chartOne r0(x)) e F` | separation | roots from `s = 1` |
| 49 | `farT1` | `factorsApart Rt(x) (chartOne r0(x)) e F` | separation | roots from `s = 1` |
| 50 | `far1` | `|ctr(T, x) − chartOne r0(x)| ≥ e/F` | separation | centre from `s = 1` (the mesh gives `gm/Sm`: `ExplicitPartMesh.mesh_real_point`) |
| 51 | `hfl` | `1 ≤ fl` | guard | lower bound |
| 52 | `hfv` | `1 ≤ fv` | guard | lower bound |
| 53 | `hfn` | `1 ≤ fn` | guard | lower bound |
| 54 | `hfd` | `1 ≤ fd` | guard | lower bound |
| 55 | `hfc` | `canonical (f(x))` | assembly | the number `f` |
| 56 | `pf` | `f(x)` is a nonnegative real | assembly | the number `f` |
| 57 | `lf` | `|f(x)| ≥ fl/fv` | assembly | the number `f` |
| 58 | `uf` | `|f(x)| ≤ fn/fd` | assembly | the number `f` |
| 59 | `hKd` | `1 ≤ Kd` | guard | lower bound |
| 60 | `hK` | `|K(x)| ≤ Kn/Kd` | guard | lower bound on `Kn/Kd` |
| 61 | `hkd` | `1 ≤ kd` | guard | lower bound |
| 62 | `hκb` | `|logMean f(x) Σ_u(r1) Σ_t(r1)| ≤ kn/kd` (the constant `κ(x) = G(1)` of the model) | assembly | `KappaLinkBound.kappa_bound` |
| 63 | `heb` | `1 ≤ eb` | guard | lower bound |
| 64 | `hFb` | `1 ≤ Fb` | guard | lower bound |
| 65 | `farb` | `|ctr(T, x) − rb(x)| ≥ eb/Fb` | separation | centre from the barrier point (`SegmentContinuationJoin.mesh_barrier_fixed`) |
| 66 | `hS` | `1 ≤ Sm(y)` | guard | lower bound |
| 67 | `hg1` | `1 ≤ gm` | guard | lower bound |
| 68 | `hA0` | `1 ≤ A0` | guard | lower bound |
| 69 | `hB0` | `1 ≤ B0` | guard | lower bound |
| 70 | `hctr` | `ctr(T(x), x) ≐ meshPoint Jm Sm a0 (i, y)` | guard | equation |
| 71 | `hr0` | `r0(x) ≐ chartOrigin Jm(y)` | guard | equation |
| 72 | `cut` | `A0·Sm(y) + B0·Nm ≤ B0·a0(y)` | guard | lower bound on `a0` |
| 73 | `hgap` | `a0(y) + gm ≤ Sm(y)` | guard | upper bound on `a0` |
| 74 | `p1` | `headedErrorNum·ld ≤ headedErrorDen·ll` | guard | lower bound on the last precision and degree |
| 75 | `p2` | `centreNum Ru(x) Rt(x) e F A0 B0 Mw ≤ e·A0·J^(d+1)` | guard | lower bound on the last degree |
| 76 | `hratio` | `Sm(y) ≤ N1·gm` | guard | lower bound on `N1` |
| 77 | `hBm` | `headCount(x)·(headCap·Kc)·Bmd′ ≤ Bmn′·nodeDen` | guard | lower bound on `Bmn′/Bmd′` |
| 78 | `eRu` | `Ru(x) ≐ append (untwistedRoots q′ J′ k′) (roots q′ J′ kp′)` | guard | equation |
| 79 | `twisted` | `|rootSum Rt(x) (ctr(T, x))| ≤ Btn/Btd` | deep input | the twist choice |

The conjunct `path` at every stage `0 < t < T(x)`, with `k` the demand of the stage `t+1`,
`p = D(t, k, x)`, `d = degree(t, p, x)`, `d′ = degree(t+1, k, x)`, `E = k + 4 + b`
(`ZeroFreeModelStage.zeroFreeSide`, then the four sides of `HeadGermStage.headedPathInputs` that do
not concern the base program):

| part | content | label |
|---|---|---|
| `zeroFreeSide` 1, 2 | `polarApart` of `ctr(t, x)` and of `ctr(t+1, x)`: distance `e/F` from the roots of both lists, from `rb(x)`, from `r0(x)` | deep input (the twisted part), separation (the rest) |
| `zeroFreeSide` 3, 4 | `|ctr(t, x) − r0(x)| ≥ e₀/F₀`, `|ctr(t+1, x) − r0(x)| ≥ e₀/F₀` | separation (for `e₀/F₀ = e/F` the fourth part of 1, 2) |
| `zeroFreeSide` 5 | `polarCap Ru(x) Rt(x) F Mw ≤ AR` | new relation, lower bound on `AR` |
| `zeroFreeSide` 6 | `2·(Az + AR) ≤ 2^kb` | new relation, lower bound on `kb` |
| `zeroFreeSide` 7, 8 | `polarRadius·2^(E+kb+3) ≤ e·2^(d+1)`, `polarRadius·2^(E+kb+3) ≤ e·J^(d′+1)` | new relation (precision with `kb` more bits), lower bound on the degrees |
| `zeroFreeSide` 9, 10 | `Mw·2F₀·2^(E+kb+3) ≤ e₀·2^(d+1)`, `Mw·2F₀·2^(E+kb+3) ≤ e₀·J^(d′+1)` | new relation (precision with `kb` more bits), lower bound on the degrees |
| `zeroFreeSide` 11 | `d′·Az·AR·2^(E+3) ≤ 128^(d′+1)` | new relation (truncation guard), lower bound on `d′` |
| `zeroFreeSide` 12 | `d·Az·AR·2^(E+3) ≤ 2^(d+1)` | new relation (truncation guard), lower bound on `d` |
| `halfSide` (twice) | positivity, caps, truncation guard and kernel recentring of the two halves of the head | as in `continuationStageFree` |
| `factorSide` | lengths, caps and change of centre of the anchor family | as in `continuationStageFree` |
| `productSide` | `2·(A + Ah) ≤ 2^b`, the two truncation guards of the outer product, `A·Ah + 1 ≤ cap` | as in `continuationStageFree` |

## Counts

`zeroFreeStage` has 79 conjuncts: 56 guards, 11 assembly, 4 separations, 4 deep inputs
(`path`, `overlap`, `far`, `twisted`), 4 new relations (`hM`, `reach`, `reach₀`, `hAz`; eight more
at every stage inside `path`). Of the 56 guards, 4 are equations (`hneg`, `hctr`, `hr0`, `eRu`), `srcF` is
the source guard (`1 ≤ q`, the twist an odd prime coprime to `q`), `lam0Pos` is a sign, 3 are upper
bounds (`reachJ`, `reachJ₀` on `J`, `hgap` on `a0`) and 47 are lower bounds. Of the 4 new
relations, `hM` and `hAz` are lower bounds, and `reach`, `reach₀` bound the step `U/V` of the path
from above by the separations `e/F`, `e₀/F₀` (with `hμ`: `|μ(x)|·128 ≤ e/(2F)`, `≤ e₀/(2F₀)`; a
relation between the step of the path and the separations, not a choice of a free field).

`continuationStageFree` has 71, in the same labels: 48 guards, 12 assembly, 4 separations
(`farU1`, `farT1`, `far1`, `farb`), 4 deep inputs, and 3 with no possible producer (`farU0`,
`farT0`, and `bnd` through them).

* Gone (7): `bnd`, `hq0`, `hκ`, `hWu`, `hWt`, `farU0`, `farT0`; with them the programs `q0`, `κ`,
  `Wu`, `Wt` and the formula `polarBounds`. No conjunct of the new stage is of the kind "no possible
  producer".
* New (15): `he₀`, `hF₀`, `hV`, `hM`, `hμ`, `reach`, `reach₀`, `reachJ`, `reachJ₀`, `hAz`, `hAg`,
  `steps` (the hypotheses of `headed_zero_free_path`; the old stage has their analogues for the old
  model hidden in its conjunct `path`, which is `headedPathInputs` of `polarProgram`, i.e. lengths,
  caps and changes of centre of the base charts and not numeric relations), and `hKM`, `hκM`, `hfM`
  (the three lower bounds on `Mw` that replace `bnd`). New parameters: `e₀`, `F₀`, `U`, `V`, `Az`,
  `AR`, `kb`.
* Changed (3): `path` (now `headedZeroFreePathInputs`), `p2` (`centreNum … ≤ e·A₀·J^(d+1)` in place
  of `polarRadius … ≤ e·J^(d+1)`), `hκb` (stated for the value `logMean f(x) Σ_u(r1) Σ_t(r1)`); and
  `overlap`, `capFT` are stated for the new base program; `hfc`, `pf`, `lf`, `uf` for `f(x)`.
* 71 − 7 + 15 = 79.

No conjunct is idle in the sense of this chain: each of the 79 is passed to a lemma in
`zero_free_stage_point`, and no hypothesis of a theorem of `ZeroFreeSegmentHeaded`,
`ZeroFreeSegmentCentre` or of this module is unused in its proof.

Not proved here: `zeroFreeSchema` itself, i.e. each of the 79 conjuncts at every mesh point, and
in `real_segment_margin_zero_free` the hypotheses of the original other than the schema. The
starting agreement `overlap` (now for `zeroFreeChart`), the cap `capFT`, the separations and the
twist choice remain hypotheses; the new relations of the inner truncated product are not checked
against the schedule (`AR` contains the list lengths). No bridge from `continuationSchemaFree` is
stated: the two models differ, and the old stage does not imply the new one.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeSegmentJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_length)
open RationalValueBounds (upper)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical qmul evaluate)
open GaussianRationalMetric (bounded qsub qnegative subst_qnegative)
open GaussianRationalReciprocal (reciprocal subst_reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open BlockNodesGuard (blockFloor)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open AnchoredChainGrid (anchoredStage)
open DensityUpperMass (kernelCap)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeStageOne)
open AnchorGermProduct (truncatedProduct)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne subst_chartOne)
open WeightedContourRH (chartOrigin)
open ReferenceModelAlgebra (logMean subst_logMean)
open PoleSumChart (polarApart)
open PoleSumStage (pathSteps)
open PoleSumAnchor (anchorFamily)
open AnchorMixedScalars (scheduleScalar)
open HeadGermFactor (headedTable)
open HeadGermStage (headedPathInputs)
open HeadGermNodes (headGrid headPosWeight headNegWeight headArgument headCount)
open HeadGermCentre (lastDegree)
open PositivityBoundHeaded (headedErrorNum headedErrorDen headed_error_den_positive)
open HeadCapRange (headCap)
open RealSegmentMesh (meshPoint)
open GeneratedExponentTables (count)
open FarRightSums (ordinals untwistedRoots)
open MarginStepInduction (allBelow)
open MarginStepPropagation (tableValue)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (familyTable transferNum transferDen)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyCharacterMargin (characterTable)
open RealSegmentMargin (closeNum)
open SegmentPositivitySchema (modelStage modelSchema)
open SegmentPositivityCut (real_segment_margin_model)
open SegmentContinuationConstant (regular_upper)
open SegmentContinuationSchema (datumList datumCentre datum_list_at datum_centre_at schema_mono)
open SegmentContinuationJoin (segmentNum segmentDen segment_den_positive)
open ZeroFreeModelAlgebra (reducedFrom)
open ZeroFreeModelChart (zeroFreeBounds centreNum)
open ZeroFreeModelWeights (reducedList subst_reducedList reduced_list_from)
open ZeroFreeModelStage (zeroFreeProgram headedZeroFreePathInputs headed_zero_free_path)
open ZeroFreeSegmentCentre (zero_free_bounds_of_lower zero_free_combined_centre_upper_of_lower)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The programs of the model that are determined by the data -/

/-- The constant `κ = G(1) = logMean f Σ_u(r1) Σ_t(r1)` of the model, as a program of the datum. -/
def kappaProgram (f r0 Ru Rt : PTm 1) : PTm 1 :=
  logMean f (rootSum Ru (length Ru) (chartOne r0)) (rootSum Rt (length Rt) (chartOne r0))

theorem kappa_program_at (f r0 Ru Rt : PTm 1) (x : PTm n) :
    inst1 (kappaProgram f r0 Ru Rt) x =
      logMean (inst1 f x) (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
        (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x))) := by
  simp only [kappaProgram, inst1, subst_logMean, subst_rootSum, subst_length, subst_chartOne]

/-- The reduced weights `(−1/f)/(r1 − p)` of the untwisted roots, as a program of the datum. -/
def untwistedWeights (f r0 Ru : PTm 1) : PTm 1 := reducedList (qnegative (reciprocal f)) r0 Ru

theorem untwisted_weights_at (f r0 Ru : PTm 1) (x : PTm n) :
    inst1 (untwistedWeights f r0 Ru) x =
      reducedList (qnegative (reciprocal (inst1 f x))) (inst1 r0 x) (inst1 Ru x) := by
  simp only [untwistedWeights, inst1, subst_reducedList, subst_qnegative, subst_reciprocal]

/-- The reduced weights `(1/f)/(r1 − p)` of the twisted roots, as a program of the datum. -/
def twistedWeights (f r0 Rt : PTm 1) : PTm 1 := reducedList (reciprocal f) r0 Rt

theorem twisted_weights_at (f r0 Rt : PTm 1) (x : PTm n) :
    inst1 (twistedWeights f r0 Rt) x = reducedList (reciprocal (inst1 f x)) (inst1 r0 x) (inst1 Rt x) := by
  simp only [twistedWeights, inst1, subst_reducedList, subst_reciprocal]

/-- **The base germ program of the continuation**: the charts of the model without partial
fractions at `s = 0` whose constant and weights are the programs above. -/
abbrev segmentProgram (K rb f r0 Ru Rt μ : PTm 1) (ctr : PTm 2) : PTm 3 :=
  zeroFreeProgram K rb (kappaProgram f r0 Ru Rt) r0 Ru (untwistedWeights f r0 Ru) Rt
    (twistedWeights f r0 Rt) μ ctr degreeProgram

/-! ### The constant fixed before the mesh -/

/-- **The one-sided bound of the untwisted root sum at a mesh point of the real segment, for the
model without partial fractions at `s = 0`, with the constant fixed before the mesh.** -/
theorem zero_free_combined_centre_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    -- (ii) the stages and the starting agreement
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram)
      (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headNegWeight g s₀ c T P)
      (headArgument g s₀ c T P) (headCount g s₀) (anchorFamily κa (scheduleScalar κa lam0 Rk pk))
      (constantCap c) (contSlack g c) Ag Ap Am A Ah b (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (inst3 (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ zero)
            (nodeStageOne g c T P x) x)
          (buffer (headPosWeight g s₀ c T P) (headArgument g s₀ c T P)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 (headCount g s₀) x)
            (pairT (succ zero) x))
          (buffer (headNegWeight g s₀ c T P) (headArgument g s₀ c T P)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 (headCount g s₀) x)
            (pairT (succ zero) x))
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 (anchorFamily κa (scheduleScalar κa lam0 Rk pk)) (succ zero)
          (nodeStageOne g c T P x) x)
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
    (final : Γ ⊢[PRAAx] le
      (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le
      (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    -- the caps of the two factors at the last stage
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capFT : Γ ⊢[PRAAx] diskCap
      (headedTable
        (inst3 (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) (scalarAt T x)
          (scalarAt P x) x)
        (buffer (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (lastDegree T P x)
          (inst1 (headCount g s₀) x) (pairT (scalarAt T x) x))
        (buffer (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) (lastDegree T P x)
          (inst1 (headCount g s₀) x) (pairT (scalarAt T x) x)) (lastDegree T P x))
      R one Af one)
    (capHT : Γ ⊢[PRAAx] diskCap
      (inst3 (anchorFamily κa (scheduleScalar κa lam0 Rk pk)) (scalarAt T x) (scalarAt P x) x)
      R one AhT one)
    -- the head at the last stage: the external cutoff and the kernel cap of the head nodes
    (hExt : Γ ⊢[PRAAx] le (succ (scalarAt (blockFloor g s₀) x)) (scalarAt s₀.externalCutoff x))
    (kcap : Γ ⊢[PRAAx] kernelCap (anchoredStage (headGrid g s₀ c T P) zero)
      (inst1 (headCount g s₀) x) (pairT (scalarAt T x) x) Kc)
    -- the anchor scalar: the rate `κa(x)/2 = −Ak/Bk` and the starting constant
    (hneg : Γ ⊢[PRAAx] qmul (inst1 κa x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint Ak Bk))
    (hRk : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hBk : Γ ⊢[PRAAx] le one Bk)
    (hrate : Γ ⊢[PRAAx] le Ak (inst1 Rk x*Bk)) (hp : Γ ⊢[PRAAx] le one (inst1 pk x))
    (lam0Pos : Γ ⊢[PRAAx] positive (inst1 lam0 x))
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamLower : Γ ⊢[PRAAx] lower
      (inst3 (scheduleScalar κa lam0 Rk pk) (scalarAt T x) (scalarAt P x) x) ll ld)
    -- the germ at the last centre
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hcan : Γ ⊢[PRAAx] canonical (inst2 ctr (scalarAt T x) x))
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (scalarAt T x) x) e F)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    -- the dictionary
    (hκ : Γ ⊢[PRAAx] inst1 κ x ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x))))
    (hWu : Γ ⊢[PRAAx] reducedFrom (inst1 Wu x) (inst1 Ru x) (qnegative (reciprocal f)) (inst1 r0 x)
      (length (inst1 Ru x)))
    (hWt : Γ ⊢[PRAAx] reducedFrom (inst1 Wt x) (inst1 Rt x) (reciprocal f) (inst1 r0 x)
      (length (inst1 Rt x)))
    (farU1 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub (inst2 ctr (scalarAt T x) x) (chartOne (inst1 r0 x))) e F)
    -- the number `f`
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (hfc : Γ ⊢[PRAAx] canonical f) (pf : Γ ⊢[PRAAx] positive f)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (uf : Γ ⊢[PRAAx] bounded f fn fd)
    -- the constants of the explicit part
    (hKd : Γ ⊢[PRAAx] le one Kd) (hK : Γ ⊢[PRAAx] bounded (inst1 K x) Kn Kd)
    (hkd : Γ ⊢[PRAAx] le one kd) (hκb : Γ ⊢[PRAAx] bounded (inst1 κ x) kn kd)
    -- the separation of the last centre from the barrier point
    (heb : Γ ⊢[PRAAx] le one eb) (hFb : Γ ⊢[PRAAx] le one Fb)
    (farb : Γ ⊢[PRAAx] lower (qsub (inst2 ctr (scalarAt T x) x) (inst1 rb x)) eb Fb)
    -- the last centre is the point of index `i` of the mesh of the real segment (datum `y`)
    (hS : Γ ⊢[PRAAx] le one (inst1 Sm y)) (hg1 : Γ ⊢[PRAAx] le one gm)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hctr : Γ ⊢[PRAAx] (inst2 ctr (scalarAt T x) x) ≐ inst2 (meshPoint Jm Sm a0) i y)
    (hr0 : Γ ⊢[PRAAx] inst1 r0 x ≐ chartOrigin (inst1 Jm y))
    (cut : Γ ⊢[PRAAx] le (A0*inst1 Sm y+B0*Nm) (B0*inst1 a0 y))
    (hgap : Γ ⊢[PRAAx] le (inst1 a0 y+gm) (inst1 Sm y))
    (hi : Γ ⊢[PRAAx] le i Nm)
    -- the payments, the ratio of the mesh and the uniform cap of the head
    (p1 : Γ ⊢[PRAAx] le (headedErrorNum T P x Af AhT*ld) (headedErrorDen T P x*ll))
    (p2 : Γ ⊢[PRAAx] le (centreNum (inst1 Ru x) (inst1 Rt x) e F A0 B0 Mw)
      ((e*A0)*pw J (succ (lastDegree T P x))))
    (hratio : Γ ⊢[PRAAx] le (inst1 Sm y) (N1*gm))
    (hBm : Γ ⊢[PRAAx] le (inst1 (headCount g s₀) x*(headCap g s₀ x*Kc)*Bmd')
      (Bmn'*nodeDen g x)) :
    Γ ⊢[PRAAx] upper
      (fstT (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr (scalarAt T x) x)))
      (fstT (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)))
      (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
      (segmentDen Kd kd fl A0 eb Bmd' fd) :=
  regular_upper _ _ (headedErrorNum T P x Af AhT) (headedErrorDen T P x) ll ld
    (inst1 (headCount g s₀) x*(headCap g s₀ x*Kc)) (nodeDen g x)
    (centreNum (inst1 Ru x) (inst1 Rt x) e F A0 B0 Mw) ((e*A0)*pw J (succ (lastDegree T P x))) fd fn
    Kn Kd kn kd fl fv A0 B0 gm (inst1 Sm y) eb Fb N1 Bmn' Bmd' (headed_error_den_positive T P x) hll
    (by ipra_pos)
    (by ipra_pos [le_trans Common.one_le_two hJ]) hfd hKd hkd hfl hA0 hg1
    heb p1 p2 hratio hBm
    (zero_free_combined_centre_upper_of_lower
      g s₀ c T P K rb κ r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 x y Ag Ap Am A Ah b R Af AhT
      f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk srcF clock
      hA path overlap hu hv hw final room hT margin hc1 hR capFT capHT hExt kcap
      hneg hRk hBk hrate hp lam0Pos hll hld lamLower he hF hJ hcan far bnd hκ hWu hWt
      farU1 farT1 far1 hfl hfv hfn hfd hfc pf lf uf hKd hK hkd hκb heb hFb farb hS hg1 hA0
      hB0 hctr hr0 cut hgap hi)

/-! ### The stage -/

/-- **The hypotheses of one continuation that ends at a mesh point**, for the model without
partial fractions at `s = 0`, as one formula of arbitrary terms (79 conjuncts; the table of the
module doc lists them in this order). -/
def zeroFreeStage (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb f r0 Ru Rt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' : PTm n)
    (q' J' k' kp' Btn Btd : PTm n) : Fm PTm n :=
  (source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)) ⋏ (
  (le (scalarAt g.gridClock x) (scalarAt s₀.logMin x)) ⋏ (
  (le (Ag+(Am+Ap)) A) ⋏ (
  (headedZeroFreePathInputs rb r0 Ru Rt ctr
      (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headNegWeight g s₀ c T P)
      (headArgument g s₀ c T P) (headCount g s₀) (anchorFamily κa (scheduleScalar κa lam0 Rk pk))
      (constantCap c) (contSlack g c)
      e F e₀ F₀ Mw J Az AR kb Ap Am A Ah b (scalarAt T x) (scalarAt P x) x) ⋏ (
  (le one e₀) ⋏ (
  (le one F₀) ⋏ (
  (le one V) ⋏ (
  (le one Mw) ⋏ (
  (bounded (inst1 μ x) U V) ⋏ (
  (le (U*num 128*(two*F)) (e*(V*one))) ⋏ (
  (le (U*num 128*(two*F₀)) (e₀*(V*one))) ⋏ (
  (le (U*(J*F)) (e*(V*num 8))) ⋏ (
  (le (U*(J*F₀)) (e₀*(V*num 8))) ⋏ (
  (le (one*(num 3*F₀)) Az) ⋏ (
  (le ((Mw*(num 3*F)+Mw*(num 3*F₀))+two*(Az*AR)) Ag) ⋏ (
  (pathSteps μ ctr (scalarAt T x) x) ⋏ (
  (chartOverlap
      (truncatedProduct
        (headedTable
          (inst3 (segmentProgram K rb f r0 Ru Rt μ ctr) (succ zero)
            (nodeStageOne g c T P x) x)
          (buffer (headPosWeight g s₀ c T P) (headArgument g s₀ c T P)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 (headCount g s₀) x)
            (pairT (succ zero) x))
          (buffer (headNegWeight g s₀ c T P) (headArgument g s₀ c T P)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 (headCount g s₀) x)
            (pairT (succ zero) x))
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 (anchorFamily κa (scheduleScalar κa lam0 Rk pk)) (succ zero)
          (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two)) ⋏ (
  (le one (scalarAt g.shiftNumerator x)) ⋏ (
  (le one (scalarAt g.shiftDenominator x)) ⋏ (
  (le one (scalarAt g.kernelDenominator x)) ⋏ (
  (le
      (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x)) ⋏ (
  (kernelRoom g (scalarAt T x) x) ⋏ (
  (lt zero (scalarAt T x)) ⋏ (
  (le
      (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x)) ⋏ (
  (le one (inst2 (constantCap c) zero x)) ⋏ (
  (le (two*one) R) ⋏ (
  (diskCap
      (headedTable
        (inst3 (segmentProgram K rb f r0 Ru Rt μ ctr) (scalarAt T x)
          (scalarAt P x) x)
        (buffer (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (lastDegree T P x)
          (inst1 (headCount g s₀) x) (pairT (scalarAt T x) x))
        (buffer (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) (lastDegree T P x)
          (inst1 (headCount g s₀) x) (pairT (scalarAt T x) x)) (lastDegree T P x))
      R one Af one) ⋏ (
  (diskCap
      (inst3 (anchorFamily κa (scheduleScalar κa lam0 Rk pk)) (scalarAt T x) (scalarAt P x) x)
      R one AhT one) ⋏ (
  (le (succ (scalarAt (blockFloor g s₀) x)) (scalarAt s₀.externalCutoff x)) ⋏ (
  (kernelCap (anchoredStage (headGrid g s₀ c T P) zero)
      (inst1 (headCount g s₀) x) (pairT (scalarAt T x) x) Kc) ⋏ (
  (qmul (inst1 κa x) LogDerivGermOverlap.half ≐ qnegative (radiusPoint Ak Bk)) ⋏ (
  (le one (inst1 Rk x)) ⋏ (
  (le one Bk) ⋏ (
  (le Ak (inst1 Rk x*Bk)) ⋏ (
  (le one (inst1 pk x)) ⋏ (
  (positive (inst1 lam0 x)) ⋏ (
  (le one ll) ⋏ (
  (le one ld) ⋏ (
  (lower
      (inst3 (scheduleScalar κa lam0 Rk pk) (scalarAt T x) (scalarAt P x) x) ll ld) ⋏ (
  (le one e) ⋏ (
  (le one F) ⋏ (
  (le two J) ⋏ (
  (canonical (inst2 ctr (scalarAt T x) x)) ⋏ (
  (polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (scalarAt T x) x) e F) ⋏ (
  (le Kn (Mw*Kd)) ⋏ (
  (le kn (Mw*kd)) ⋏ (
  (le (fv*F) (Mw*e)) ⋏ (
  (factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F) ⋏ (
  (factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F) ⋏ (
  (lower (qsub (inst2 ctr (scalarAt T x) x) (chartOne (inst1 r0 x))) e F) ⋏ (
  (le one fl) ⋏ (
  (le one fv) ⋏ (
  (le one fn) ⋏ (
  (le one fd) ⋏ (
  (canonical (inst1 f x)) ⋏ (
  (positive (inst1 f x)) ⋏ (
  (lower (inst1 f x) fl fv) ⋏ (
  (bounded (inst1 f x) fn fd) ⋏ (
  (le one Kd) ⋏ (
  (bounded (inst1 K x) Kn Kd) ⋏ (
  (le one kd) ⋏ (
  (bounded
    (logMean (inst1 f x)
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x)))) kn kd) ⋏ (
  (le one eb) ⋏ (
  (le one Fb) ⋏ (
  (lower (qsub (inst2 ctr (scalarAt T x) x) (inst1 rb x)) eb Fb) ⋏ (
  (le one (inst1 Sm y)) ⋏ (
  (le one gm) ⋏ (
  (le one A0) ⋏ (
  (le one B0) ⋏ (
  ((inst2 ctr (scalarAt T x) x) ≐ inst2 (meshPoint Jm Sm a0) i y) ⋏ (
  (inst1 r0 x ≐ chartOrigin (inst1 Jm y)) ⋏ (
  (le (A0*inst1 Sm y+B0*Nm) (B0*inst1 a0 y)) ⋏ (
  (le (inst1 a0 y+gm) (inst1 Sm y)) ⋏ (
  (le (headedErrorNum T P x Af AhT*ld) (headedErrorDen T P x*ll)) ⋏ (
  (le (centreNum (inst1 Ru x) (inst1 Rt x) e F A0 B0 Mw)
      ((e*A0)*pw J (succ (lastDegree T P x)))) ⋏ (
  (le (inst1 Sm y) (N1*gm)) ⋏ (
  (le (inst1 (headCount g s₀) x*(headCap g s₀ x*Kc)*Bmd')
      (Bmn'*nodeDen g x)) ⋏ (
  (inst1 Ru x ≐ append (untwistedRoots q' J' k') (PrincipalTaylorSplit.roots q' J' kp')) ⋏ (
  (bounded (rootSum (inst1 Rt x) (length (inst1 Rt x))
      (inst2 ctr (scalarAt T x) x)) Btn Btd)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- **One datum: the stage gives the identifications, the one-sided bound with the constant fixed
before the mesh, and the bound of the twisted root sum.** The bounds `zeroFreeBounds` of the model
are produced (`zero_free_bounds_of_lower`), the weights are those of `reduced_list_from`, the
constant `κ` is its definition, and the path inputs are those of
`ZeroFreeModelStage.headed_zero_free_path`. -/
theorem zero_free_stage_point (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb f r0 Ru Rt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' : PTm n)
    (q' J' k' kp' Btn Btd : PTm n)
    (hi : Γ ⊢[PRAAx] le i Nm)
    (h : Γ ⊢[PRAAx] zeroFreeStage
      g s₀ c T P K rb f r0 Ru Rt μ κa lam0 Rk pk ctr Jm Sm a0 x y Ag Ap Am A
      Ah b R Af AhT e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb
      Ak Bk N1 Bmn' Bmd' q' J' k' kp' Btn Btd) :
    Γ ⊢[PRAAx]
      ((inst1 Ru x ≐ append (untwistedRoots q' J' k') (PrincipalTaylorSplit.roots q' J' kp')) ⋏
        (inst2 ctr (scalarAt T x) x ≐ inst2 (meshPoint Jm Sm a0) i y)) ⋏
      (upper (fstT (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr (scalarAt T x) x)))
          (fstT (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)))
          (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
          (segmentDen Kd kd fl A0 eb Bmd' fd) ⋏
        bounded (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)) Btn Btd) := by
  unfold zeroFreeStage at h
  have srcF := h.andE₁
  have r1 := h.andE₂
  have clock := r1.andE₁
  have r2 := r1.andE₂
  have hA := r2.andE₁
  have r3 := r2.andE₂
  have path := r3.andE₁
  have r4 := r3.andE₂
  have he₀ := r4.andE₁
  have r5 := r4.andE₂
  have hF₀ := r5.andE₁
  have r6 := r5.andE₂
  have hV := r6.andE₁
  have r7 := r6.andE₂
  have hM := r7.andE₁
  have r8 := r7.andE₂
  have hμ := r8.andE₁
  have r9 := r8.andE₂
  have reach := r9.andE₁
  have r10 := r9.andE₂
  have reach₀ := r10.andE₁
  have r11 := r10.andE₂
  have reachJ := r11.andE₁
  have r12 := r11.andE₂
  have reachJ₀ := r12.andE₁
  have r13 := r12.andE₂
  have hAz := r13.andE₁
  have r14 := r13.andE₂
  have hAg := r14.andE₁
  have r15 := r14.andE₂
  have steps := r15.andE₁
  have r16 := r15.andE₂
  have overlap := r16.andE₁
  have r17 := r16.andE₂
  have hu := r17.andE₁
  have r18 := r17.andE₂
  have hv := r18.andE₁
  have r19 := r18.andE₂
  have hw := r19.andE₁
  have r20 := r19.andE₂
  have final := r20.andE₁
  have r21 := r20.andE₂
  have room := r21.andE₁
  have r22 := r21.andE₂
  have hT := r22.andE₁
  have r23 := r22.andE₂
  have margin := r23.andE₁
  have r24 := r23.andE₂
  have hc1 := r24.andE₁
  have r25 := r24.andE₂
  have hR := r25.andE₁
  have r26 := r25.andE₂
  have capFT := r26.andE₁
  have r27 := r26.andE₂
  have capHT := r27.andE₁
  have r28 := r27.andE₂
  have hExt := r28.andE₁
  have r29 := r28.andE₂
  have kcap := r29.andE₁
  have r30 := r29.andE₂
  have hneg := r30.andE₁
  have r31 := r30.andE₂
  have hRk := r31.andE₁
  have r32 := r31.andE₂
  have hBk := r32.andE₁
  have r33 := r32.andE₂
  have hrate := r33.andE₁
  have r34 := r33.andE₂
  have hp := r34.andE₁
  have r35 := r34.andE₂
  have lam0Pos := r35.andE₁
  have r36 := r35.andE₂
  have hll := r36.andE₁
  have r37 := r36.andE₂
  have hld := r37.andE₁
  have r38 := r37.andE₂
  have lamLower := r38.andE₁
  have r39 := r38.andE₂
  have he := r39.andE₁
  have r40 := r39.andE₂
  have hF := r40.andE₁
  have r41 := r40.andE₂
  have hJ := r41.andE₁
  have r42 := r41.andE₂
  have hcan := r42.andE₁
  have r43 := r42.andE₂
  have far := r43.andE₁
  have r44 := r43.andE₂
  have hKM := r44.andE₁
  have r45 := r44.andE₂
  have hκM := r45.andE₁
  have r46 := r45.andE₂
  have hfM := r46.andE₁
  have r47 := r46.andE₂
  have farU1 := r47.andE₁
  have r48 := r47.andE₂
  have farT1 := r48.andE₁
  have r49 := r48.andE₂
  have far1 := r49.andE₁
  have r50 := r49.andE₂
  have hfl := r50.andE₁
  have r51 := r50.andE₂
  have hfv := r51.andE₁
  have r52 := r51.andE₂
  have hfn := r52.andE₁
  have r53 := r52.andE₂
  have hfd := r53.andE₁
  have r54 := r53.andE₂
  have hfc := r54.andE₁
  have r55 := r54.andE₂
  have pf := r55.andE₁
  have r56 := r55.andE₂
  have lf := r56.andE₁
  have r57 := r56.andE₂
  have uf := r57.andE₁
  have r58 := r57.andE₂
  have hKd := r58.andE₁
  have r59 := r58.andE₂
  have hK := r59.andE₁
  have r60 := r59.andE₂
  have hkd := r60.andE₁
  have r61 := r60.andE₂
  have hκb := r61.andE₁
  have r62 := r61.andE₂
  have heb := r62.andE₁
  have r63 := r62.andE₂
  have hFb := r63.andE₁
  have r64 := r63.andE₂
  have farb := r64.andE₁
  have r65 := r64.andE₂
  have hS := r65.andE₁
  have r66 := r65.andE₂
  have hg1 := r66.andE₁
  have r67 := r66.andE₂
  have hA0 := r67.andE₁
  have r68 := r67.andE₂
  have hB0 := r68.andE₁
  have r69 := r68.andE₂
  have hctr := r69.andE₁
  have r70 := r69.andE₂
  have hr0 := r70.andE₁
  have r71 := r70.andE₂
  have cut := r71.andE₁
  have r72 := r71.andE₂
  have hgap := r72.andE₁
  have r73 := r72.andE₂
  have p1 := r73.andE₁
  have r74 := r73.andE₂
  have p2 := r74.andE₁
  have r75 := r74.andE₂
  have hratio := r75.andE₁
  have r76 := r75.andE₂
  have hBm := r76.andE₁
  have r77 := r76.andE₂
  have eRu := r77.andE₁
  have twisted := r77.andE₂
  have hκb' : Γ ⊢[PRAAx] bounded (inst1 (kappaProgram f r0 Ru Rt) x) kn kd := by
    rw [kappa_program_at]; exact hκb
  have hκ : Γ ⊢[PRAAx] inst1 (kappaProgram f r0 Ru Rt) x ≐ logMean (inst1 f x)
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x))) := by
    rw [kappa_program_at]; exact .eqRefl _
  have hWu : Γ ⊢[PRAAx] reducedFrom (inst1 (untwistedWeights f r0 Ru) x) (inst1 Ru x)
      (qnegative (reciprocal (inst1 f x))) (inst1 r0 x) (length (inst1 Ru x)) := by
    rw [untwisted_weights_at]; exact reduced_list_from _ _ _
  have hWt : Γ ⊢[PRAAx] reducedFrom (inst1 (twistedWeights f r0 Rt) x) (inst1 Rt x)
      (reciprocal (inst1 f x)) (inst1 r0 x) (length (inst1 Rt x)) := by
    rw [twisted_weights_at]; exact reduced_list_from _ _ _
  have bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 (kappaProgram f r0 Ru Rt) x) (inst1 Ru x)
      (inst1 (untwistedWeights f r0 Ru) x) (inst1 Rt x) (inst1 (twistedWeights f r0 Rt) x) Mw := by
    rw [untwisted_weights_at, twisted_weights_at]
    exact zero_free_bounds_of_lower (inst1 K x) (inst1 (kappaProgram f r0 Ru Rt) x) (inst1 f x)
      (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) e F Mw Kn Kd kn kd fl fv he hF hKd hkd hfl hfv hK hκb'
      lf farU1 farT1 hKM hκM hfM
  have path' := headed_zero_free_path K rb (kappaProgram f r0 Ru Rt) r0 Ru (untwistedWeights f r0 Ru)
    Rt (twistedWeights f r0 Rt) μ ctr (headPosWeight g s₀ c T P) (headArgument g s₀ c T P)
    (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) (headCount g s₀)
    (anchorFamily κa (scheduleScalar κa lam0 Rk pk)) (constantCap c) (contSlack g c)
    e F e₀ F₀ Mw U V J Az AR Ag kb Ap Am A Ah b (scalarAt T x) (scalarAt P x) x he hF he₀ hF₀ hV hM
    hJ bnd hμ reach reach₀ reachJ reachJ₀ hAz hAg steps path
  exact .andI (.andI eRu hctr)
    (.andI
      (zero_free_combined_centre_paid
        g s₀ c T P K rb (kappaProgram f r0 Ru Rt) r0 Ru (untwistedWeights f r0 Ru) Rt
        (twistedWeights f r0 Rt) μ κa lam0 Rk pk ctr Jm Sm a0 x y Ag Ap Am A
        Ah b R Af AhT (inst1 f x) e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk
        N1 Bmn' Bmd' srcF clock hA path' overlap hu hv hw final room hT margin
        hc1 hR capFT capHT hExt kcap hneg hRk hBk hrate hp lam0Pos hll hld lamLower he hF hJ hcan
        far bnd hκ hWu hWt farU1 farT1 far1 hfl hfv hfn hfd hfc pf lf uf hKd hK hkd
        hκb' heb hFb farb hS hg1 hA0 hB0 hctr hr0 cut hgap hi p1 p2 hratio hBm)
      twisted)

/-- **One mesh point: the hypotheses of the continuation with the datum `X(i, y)` give
`modelStage` with the constant fixed before the mesh.** -/
theorem model_stage_of_zero_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb f r0 Ru Rt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (X : PTm 2) (y Ag Ap Am A Ah b R Af AhT : PTm n)
    (e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' q' J' k' kp' Btn Btd : PTm n)
    (hi : Γ ⊢[PRAAx] le i Nm)
    (h : Γ ⊢[PRAAx] zeroFreeStage
      g s₀ c T P K rb f r0 Ru Rt μ κa lam0 Rk pk ctr Jm Sm a0 (inst2 X i y) y Ag Ap Am A
      Ah b R Af AhT e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb
      Ak Bk N1 Bmn' Bmd' q' J' k' kp' Btn Btd) :
    Γ ⊢[PRAAx] modelStage (meshPoint Jm Sm a0) (datumList Ru X) (datumList Rt X)
      (datumCentre ctr T X) q' J' k' kp' (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
      (segmentDen Kd kd fl A0 eb Bmd' fd) Btn Btd i y := by
  unfold modelStage
  rw [datum_list_at, datum_list_at, datum_centre_at]
  exact zero_free_stage_point
    g s₀ c T P K rb f r0 Ru Rt μ κa lam0 Rk pk ctr Jm Sm a0 (inst2 X i y) y Ag Ap Am A
    Ah b R Af AhT e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb
    Ak Bk N1 Bmn' Bmd' q' J' k' kp' Btn Btd hi h

/-! ### The schema -/

/-- **The hypotheses of the continuations that end at the mesh points.** For every `i < Nm`: the
margins of the product table at all `j ≤ i` give `zeroFreeStage` at the `i`-th mesh point, for the
continuation with the datum `X(i, y)`. -/
def zeroFreeSchema (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb f r0 Ru Rt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (μm δm : PTm 2) (q k kp : PTm 1)
    (X Ag Ap Am A Ah b R Af AhT e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Ak Bk : PTm 2)
    (Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q Jm k kp)
      (succ (count q))) (meshPoint Jm Sm a0)) μm δm (var 0) (Syn.shift y) ⟶
    zeroFreeStage
      g s₀ c T P K rb f r0 Ru Rt μ κa lam0 Rk pk ctr Jm Sm a0
      (inst2 X (var 0) (Syn.shift y)) (Syn.shift y) (inst2 Ag (var 0) (Syn.shift y))
      (inst2 Ap (var 0) (Syn.shift y)) (inst2 Am (var 0) (Syn.shift y))
      (inst2 A (var 0) (Syn.shift y)) (inst2 Ah (var 0) (Syn.shift y))
      (inst2 b (var 0) (Syn.shift y)) (inst2 R (var 0) (Syn.shift y))
      (inst2 Af (var 0) (Syn.shift y)) (inst2 AhT (var 0) (Syn.shift y))
      (inst2 e (var 0) (Syn.shift y)) (inst2 F (var 0) (Syn.shift y))
      (inst2 e₀ (var 0) (Syn.shift y)) (inst2 F₀ (var 0) (Syn.shift y))
      (inst2 Mw (var 0) (Syn.shift y)) (inst2 U (var 0) (Syn.shift y))
      (inst2 V (var 0) (Syn.shift y)) (inst2 J (var 0) (Syn.shift y))
      (inst2 Az (var 0) (Syn.shift y)) (inst2 AR (var 0) (Syn.shift y))
      (inst2 kb (var 0) (Syn.shift y)) (inst2 ll (var 0) (Syn.shift y))
      (inst2 ld (var 0) (Syn.shift y)) (inst2 Kc (var 0) (Syn.shift y)) (Syn.shift Kn)
      (Syn.shift Kd) (Syn.shift kn) (Syn.shift kd) (Syn.shift fl) (Syn.shift fv) (Syn.shift fn)
      (Syn.shift fd) (Syn.shift Nm) (var 0) (Syn.shift gm) (Syn.shift A0) (Syn.shift B0)
      (Syn.shift eb) (Syn.shift Fb) (inst2 Ak (var 0) (Syn.shift y))
      (inst2 Bk (var 0) (Syn.shift y)) (Syn.shift N1) (Syn.shift Bmn') (Syn.shift Bmd')
      (inst1 q (Syn.shift y)) (inst1 Jm (Syn.shift y)) (inst1 k (Syn.shift y))
      (inst1 kp (Syn.shift y)) (Syn.shift Btn) (Syn.shift Btd))

/-- **`modelSchema` with the constant fixed before the mesh, from the hypotheses of the
continuations that end at the mesh points.** -/
theorem model_schema_of_zero_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb f r0 Ru Rt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (μm δm : PTm 2) (q k kp : PTm 1)
    (X Ag Ap Am A Ah b R Af AhT e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Ak Bk : PTm 2)
    (Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y : PTm n)
    (H : Γ ⊢[PRAAx] zeroFreeSchema
      g s₀ c T P K rb f r0 Ru Rt μ κa lam0 Rk pk ctr Jm Sm a0 μm δm q k kp
      X Ag Ap Am A Ah b R Af AhT e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Ak Bk
      Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y) :
    Γ ⊢[PRAAx] modelSchema (meshPoint Jm Sm a0) (datumList Ru X) (datumList Rt X)
      (datumCentre ctr T X) μm δm q Jm k kp (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
      (segmentDen Kd kd fl A0 eb Bmd' fd) Btn Btd Nm y := by
  unfold zeroFreeSchema at H
  unfold modelSchema
  refine schema_mono H (.impI ?_)
  simpa only [Syn.shift, PTm.subst_mul, PTm.subst_add, PTm.subst_succ, PTm.subst_zero, two, one]
    using model_stage_of_zero_free
      g s₀ c T P K rb f r0 Ru Rt μ κa lam0 Rk pk ctr Jm Sm a0 X
      (Syn.shift y) (inst2 Ag (var 0) (Syn.shift y)) (inst2 Ap (var 0) (Syn.shift y))
      (inst2 Am (var 0) (Syn.shift y)) (inst2 A (var 0) (Syn.shift y))
      (inst2 Ah (var 0) (Syn.shift y)) (inst2 b (var 0) (Syn.shift y))
      (inst2 R (var 0) (Syn.shift y)) (inst2 Af (var 0) (Syn.shift y))
      (inst2 AhT (var 0) (Syn.shift y)) (inst2 e (var 0) (Syn.shift y))
      (inst2 F (var 0) (Syn.shift y)) (inst2 e₀ (var 0) (Syn.shift y))
      (inst2 F₀ (var 0) (Syn.shift y)) (inst2 Mw (var 0) (Syn.shift y))
      (inst2 U (var 0) (Syn.shift y)) (inst2 V (var 0) (Syn.shift y))
      (inst2 J (var 0) (Syn.shift y)) (inst2 Az (var 0) (Syn.shift y))
      (inst2 AR (var 0) (Syn.shift y)) (inst2 kb (var 0) (Syn.shift y))
      (inst2 ll (var 0) (Syn.shift y)) (inst2 ld (var 0) (Syn.shift y))
      (inst2 Kc (var 0) (Syn.shift y)) (Syn.shift Kn) (Syn.shift Kd) (Syn.shift kn) (Syn.shift kd)
      (Syn.shift fl) (Syn.shift fv) (Syn.shift fn) (Syn.shift fd) (Syn.shift Nm) (var 0)
      (Syn.shift gm) (Syn.shift A0) (Syn.shift B0) (Syn.shift eb) (Syn.shift Fb)
      (inst2 Ak (var 0) (Syn.shift y)) (inst2 Bk (var 0) (Syn.shift y)) (Syn.shift N1)
      (Syn.shift Bmn') (Syn.shift Bmd') (inst1 q (Syn.shift y)) (inst1 Jm (Syn.shift y))
      (inst1 k (Syn.shift y)) (inst1 kp (Syn.shift y)) (Syn.shift Btn) (Syn.shift Btd)
      (le_of_lt Prf.hyp1.wk) Prf.hyp0

/-- **The margin on the real mesh from the hypotheses of the continuations that end at the mesh
points, for the model without partial fractions at `s = 0`.** The conclusion is that of
`PositivityFreeSegment.real_segment_margin_continuation_free`, verbatim. -/
theorem real_segment_margin_zero_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb f r0 Ru Rt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (q k kp a D Gn B Ek : PTm 1)
    (X Ag Ap Am A Ah b R Af AhT e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Ak Bk : PTm 2)
    (Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y j t : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q y ≐ succ (pred (inst1 q y)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k y))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q y) (inst1 Jm y) (inst1 kp y) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D y))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek y)) (hB : Γ ⊢[PRAAx] le one (inst1 B y))
    (ha : Γ ⊢[PRAAx] le one (inst1 a y))
    (eS : Γ ⊢[PRAAx] inst1 Sm y ≐ two*(t*succ (inst1 Gn y)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q y) (inst1 Jm y)) (succ (count (inst1 q y)))*inst1 D y*
        pw two (two*succ (inst1 Gn y)))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (inst1 Sm y))
    (cut : Γ ⊢[PRAAx] le (inst1 Sm y+two*Nm) (two*inst1 a0 y))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 y) (num 4*inst1 Sm y))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q y) (inst1 Jm y) (inst1 k y) (inst1 kp y))
        (inst2 (meshPoint Jm Sm a0) zero y)) (inst1 a y) (inst1 D y))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek y) (unit (succ (inst1 k y))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek y) (unit (succ (inst1 kp y))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D y*(two*pw two (two*succ (inst1 Gn y)))*
        pw (charCap (inst1 q y) (inst1 Jm y)) (count (inst1 q y)))
      (inst1 B y))
    (small : Γ ⊢[PRAAx] le (two*inst1 B y) (inst1 Ek y))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q y))*inst1 (closeNum (num 8) q Jm B) y)
      (inst1 Ek y))
    -- the constants independent of the mesh point
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd) (hfl : Γ ⊢[PRAAx] le one fl)
    (hA0 : Γ ⊢[PRAAx] le one A0) (heb : Γ ⊢[PRAAx] le one eb) (hBmd : Γ ⊢[PRAAx] le one Bmd')
    (hfd : Γ ⊢[PRAAx] le one fd) (hBt : Γ ⊢[PRAAx] le one Btd)
    (hG : Γ ⊢[PRAAx] le
      ((segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)*Btd+
        Btn*(segmentDen Kd kd fl A0 eb Bmd' fd))
      (inst1 Gn y*((segmentDen Kd kd fl A0 eb Bmd' fd)*Btd)))
    (H : Γ ⊢[PRAAx] zeroFreeSchema
      g s₀ c T P K rb f r0 Ru Rt μ κa lam0 Rk pk ctr Jm Sm a0
      (closedNum a D (transferNum (succ (count q)) one Sm (closeNum (num 8) q Jm B) Ek Gn Sm)
        (transferDen Sm Ek Sm) (num 8) one Sm (pw (charCap q Jm) (succ (count q))))
      (closedDen D (transferDen Sm Ek Sm) Sm) q k kp
      X Ag Ap Am A Ah b R Af AhT e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Ak Bk
      Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q y) (inst1 Jm y) (inst1 k y) (inst1 kp y))
        (inst2 (meshPoint Jm Sm a0) j y)) (inst1 a y)
      (inst1 D y*(two*pw two (two*succ (inst1 Gn y)))) :=
  real_segment_margin_model q Jm k kp a D Gn B Ek Sm a0 (datumList Ru X) (datumList Rt X)
    (datumCentre ctr T X) Nm y j t (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
    (segmentDen Kd kd fl A0 eb Bmd' fd) Btn Btd hj hq hk hsp hD hEk hB ha eS ht hNmS cut hr start hEk1
    hEk2 hBfloor small hEkN
    (segment_den_positive Kd kd fl A0 eb Bmd' fd hKd hkd hfl hA0 heb hBmd hfd) hBt hG
    (model_schema_of_zero_free
      g s₀ c T P K rb f r0 Ru Rt μ κa lam0 Rk pk ctr Jm Sm a0 _ _ q k kp
      X Ag Ap Am A Ah b R Af AhT e F e₀ F₀ Mw U V J Az AR kb ll ld Kc Ak Bk
      Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y H)

#print axioms zero_free_combined_centre_paid
#print axioms zero_free_stage_point
#print axioms model_stage_of_zero_free
#print axioms model_schema_of_zero_free
#print axioms real_segment_margin_zero_free

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeSegmentJoin
