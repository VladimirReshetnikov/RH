import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentContinuationCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentContinuationSchema

/-!
# The one-sided bound of the continuations that end at the mesh points, as `modelSchema`

Notation of `SegmentContinuationCentre` (the datum `x` of the continuation, the datum `y` of the
mesh, the mesh index `i`, `d = lastDegree T P x`, `S = Sm(y)`), of `SegmentContinuationConstant`
(the payments) and of `SegmentContinuationSchema` (`datumList`, `datumCentre`, `schema_mono`).

## The constant, fixed before the mesh

    `segmentNum Kn Kd kn kd fl fv A₀ B₀ N₁ eb Fb Bmn′ Bmd′ fn / segmentDen Kd kd fl A₀ eb Bmd′ fd`
    `   = (2 + Kn·Fb/(Kd·eb) + fv·B₀·N₁/(fl·A₀) + kn·N₁/kd + Bmn′/Bmd′)·fn/fd`

(`paidNum/paidDen` at the bound of the regular part with the separations `A₀/B₀`, `1/N₁`, `eb/Fb`).
It contains neither the mesh denominator `S` nor the refinement, neither the root separation `e/F`
nor the cap `Mw` of the weights, neither the last degree nor the last precision.

## Results

* `mesh_barrier_fixed`: the hypothesis `farb` with `eb/Fb = 1/Nb` for a real barrier vertex of the
  mesh at distance at least `gb/S ≥ 1/Nb` to the left of the mesh
  (`ExplicitPartMesh.mesh_barrier_lower` and `GaussianRationalLowerOrder.lower_mono`);
* `combined_centre_paid`: **`combined_centre_upper_of_lower` with the constant above**, at one
  datum `x`, one mesh datum `y` and one index `i` (arbitrary terms, arbitrary context), under

      (p1) `headedErrorNum T P x Af AhT·ld ≤ headedErrorDen T P x·ll`   (`E₁·ld/ll ≤ 1`),
      (p2) `polarRadius Ru(x) Rt(x) F Mw ≤ e·J^(d+1)`                   (`A/(e·J^(d+1)) ≤ 1`),
      `hratio : S ≤ N₁·gm`,
      `hBm : headCount(x)·(headCap g s₀ x·Kc)·Bmd′ ≤ Bmn′·nodeDen g x`   (`Bm ≤ Bmn′/Bmd′`);

* `continuationStage`: the conjunction of ALL hypotheses of `combined_centre_paid` other than
  `hi : i ≤ Nm`, of `eRu : Ru(x) ≐ append (untwistedRoots q′ J′ k′) (roots q′ J′ kp′)` and of
  `twisted : |rootSum Rt(x) ctr(T(x), x)| ≤ Btn/Btd`, as one formula of arbitrary terms;
* `model_stage_of_continuation`: for a datum program `X : PTm 2`, `continuationStage` at
  `x = X(i, y)` and `i ≤ Nm` give `modelStage (meshPoint Jm Sm a₀) (datumList Ru X)
  (datumList Rt X) (datumCentre ctr T X) q′ J′ k′ kp′ segmentNum segmentDen Btn Btd i y`
  (`hctr` is the identification `z(i, y) ≐ c(i, y)` of `modelStage` and the position of the
  centre for the explicit part at once);
* `continuationSchema`: for every `i < Nm`, IF `allBelow (tableValue (familyTable …)
  (meshPoint Jm Sm a₀)) μm δm i y` THEN `continuationStage` at the datum `X(i, y)`, where
  `Ag, Ap, Am, A, Ah, b, R, Af, AhT, κ, f, e, F, Mw, J, ll, ld, Kc, Ak, Bk` are values at
  `(i, y)` of programs (they may depend on the mesh point) and
  `Kn, Kd, kn, kd, fl, fv, fn, fd, gm, A₀, B₀, eb, Fb, N₁, Bmn′, Bmd′, Btn, Btd, Nm` are terms of
  the outer context. The binder and the antecedent are those of
  `SegmentPositivitySchema.modelSchema` (with `c = meshPoint Jm Sm a₀`, `J = Jm`), literally;
* `model_schema_of_continuation`: **`continuationSchema` gives `modelSchema` with the constant
  `segmentNum/segmentDen`**;
* `real_segment_margin_continuation`: `SegmentPositivityCut.real_segment_margin_model` with
  `modelSchema` replaced by `continuationSchema`.

No substitution lemma is stated for `continuationStage` and `continuationSchema`: the schema is
eliminated at the bound variable by `Prf.allOpen` (`schema_mono`), which needs none. To carry
`continuationSchema` under a further binder one would need substitution lemmas for every formula
of the stage.

Not proved here: `continuationSchema` itself, i.e. every hypothesis listed in
`SegmentContinuationCentre` at every mesh point, the two payments, `hratio`, `hBm`, `eRu` and
`twisted`; in `real_segment_margin_continuation` also the hypotheses of
`real_segment_margin_explicit` other than `pos`, positivity of the outer denominators and the
inequality between `Gn` and the row constant.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentContinuationJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open RationalValueBounds (upper)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical qmul evaluate)
open GaussianRationalMetric (bounded qsub qnegative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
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
open BlockNodesGuard (blockFloor)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open AnchoredChainGrid (anchoredStage)
open DensityUpperMass (kernelCap)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open AnchorGermProduct (truncatedProduct)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open WeightedContourRH (chartOrigin)
open ReferenceModelAlgebra (logMean)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius)
open PoleSumStage (polarProgram)
open PoleSumAnchor (anchorFamily)
open AnchorMixedScalars (scheduleScalar)
open HeadGermFactor (headedTable)
open HeadGermStage (headedPathInputs)
open HeadGermNodes (headGrid headPosWeight headNegWeight headArgument headCount)
open HeadGermCentre (lastDegree)
open PositivityBoundHeaded (headedErrorNum headedErrorDen headed_error_den_positive)
open HeadCapRange (headCap)
open ExplicitPartRegular (regularNum regularDen)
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
open SegmentContinuationCentre (combined_centre_upper_of_lower)
open SegmentContinuationConstant (paidNum paidDen regular_upper)
open SegmentContinuationSchema (datumList datumCentre datum_list_at datum_centre_at schema_mono)
open QuadraticRightBoxGrid (centeredVertex)
open ExplicitPartMesh (mesh_barrier_lower)
open GaussianRationalLowerOrder (lower_mono)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of `(2 + Kn·Fb/(Kd·eb) + fv·B₀·N₁/(fl·A₀) + kn·N₁/kd + Bmn/Bmd)·fn/fd`. -/
abbrev segmentNum (Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn Bmd fn : PTm n) : PTm n :=
  paidNum (regularNum Kn Kd kn kd fl fv A0 B0 one N1 eb Fb) (regularDen Kd kd fl A0 one eb) Bmn Bmd
    fn

/-- The denominator of `(2 + Kn·Fb/(Kd·eb) + fv·B₀·N₁/(fl·A₀) + kn·N₁/kd + Bmn/Bmd)·fn/fd`. -/
abbrev segmentDen (Kd kd fl A0 eb Bmd fd : PTm n) : PTm n :=
  paidDen (regularDen Kd kd fl A0 one eb) Bmd fd

theorem segment_den_positive (Kd kd fl A0 eb Bmd fd : PTm n) (hKd : Γ ⊢[PRAAx] le one Kd)
    (hkd : Γ ⊢[PRAAx] le one kd) (hfl : Γ ⊢[PRAAx] le one fl) (hA0 : Γ ⊢[PRAAx] le one A0)
    (heb : Γ ⊢[PRAAx] le one eb) (hBmd : Γ ⊢[PRAAx] le one Bmd) (hfd : Γ ⊢[PRAAx] le one fd) :
    Γ ⊢[PRAAx] le one (segmentDen Kd kd fl A0 eb Bmd fd) := by ipra_pos

/-- **The separation of the mesh points from a real barrier vertex, in a form independent of the
refinement of the mesh**: `|c(i, y) − rb| ≥ 1/Nb` for `rb ≐ centeredVertex J(y) S(y) 0 ib 0`,
`ib + gb + Nm ≤ a₀` and `S ≤ Nb·gb` (the hypothesis `farb` with `eb/Fb = 1/Nb`). -/
theorem mesh_barrier_fixed (J S a0 : PTm 1) (Nm i y c rb ib gb Nb : PTm n)
    (hS : Γ ⊢[PRAAx] le one (inst1 S y)) (hNb : Γ ⊢[PRAAx] le one Nb)
    (hc : Γ ⊢[PRAAx] c ≐ inst2 (meshPoint J S a0) i y)
    (hrb : Γ ⊢[PRAAx] rb ≐ centeredVertex (inst1 J y) (inst1 S y) zero ib zero)
    (hb : Γ ⊢[PRAAx] le (ib+gb+Nm) (inst1 a0 y)) (hi : Γ ⊢[PRAAx] le i Nm)
    (hratio : Γ ⊢[PRAAx] le (inst1 S y) (Nb*gb)) : Γ ⊢[PRAAx] lower (qsub c rb) one Nb :=
  lower_mono _ gb (inst1 S y) one Nb hS hNb
    (le_congr (one_mul (inst1 S y)).eqSymm (mul_comm Nb gb) hratio)
    (mesh_barrier_lower J S a0 Nm i y c rb ib gb hS hc hrb hb hi)

/-- **The one-sided bound of the untwisted root sum at a mesh point of the real segment, with
the constant fixed before the mesh.** -/
theorem combined_centre_paid (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀)
      (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M) (nodeWindow g s₀ c T P x) x)
    -- (ii) the stages and the starting agreement
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram)
      (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headNegWeight g s₀ c T P)
      (headArgument g s₀ c T P) (headCount g s₀) (anchorFamily κa (scheduleScalar κa lam0 Rk pk))
      (constantCap c) (contSlack g c) Ag Ap Am A Ah b (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ zero)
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
        (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (scalarAt T x)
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
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] inst1 q0 x ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst1 r0 x))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst1 r0 x)))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x))))
    (hWu : Γ ⊢[PRAAx] weightsFrom (inst1 Wu x) (inst1 Ru x) (reciprocal f) (inst1 r0 x)
      (length (inst1 Ru x)))
    (hWt : Γ ⊢[PRAAx] weightsFrom (inst1 Wt x) (inst1 Rt x) (qnegative (reciprocal f)) (inst1 r0 x)
      (length (inst1 Rt x)))
    (farU0 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (inst1 r0 x) e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (inst1 r0 x) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub (inst2 ctr (scalarAt T x) x) (chartOne (inst1 r0 x))) e F)
    -- the number `f`
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (hfc : Γ ⊢[PRAAx] canonical f) (pf : Γ ⊢[PRAAx] positive f)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (uf : Γ ⊢[PRAAx] bounded f fn fd)
    -- the constants of the explicit part
    (hKd : Γ ⊢[PRAAx] le one Kd) (hK : Γ ⊢[PRAAx] bounded (inst1 K x) Kn Kd)
    (hkd : Γ ⊢[PRAAx] le one kd) (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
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
    (p2 : Γ ⊢[PRAAx] le (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw)
      (e*pw J (succ (lastDegree T P x))))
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
    (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw) (e*pw J (succ (lastDegree T P x))) fd fn Kn Kd kn
    kd fl fv A0 B0 gm (inst1 Sm y) eb Fb N1 Bmn' Bmd' (headed_error_den_positive T P x) hll
    (by ipra_pos)
    (by ipra_pos [le_trans Common.one_le_two hJ]) hfd hKd hkd hfl hA0 hg1
    heb p1 p2 hratio hBm
    (combined_centre_upper_of_lower
      g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 x y Ag Ap Am A Ah b R Af AhT
      κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk srcF srcG clock
      unitAtNodes scalar hA path overlap hu hv hw final room hT margin hc1 hR capFT capHT hExt kcap
      hneg hRk hBk hrate hp lam0Pos hll hld lamLower he hF hJ hcan far bnd hq0 hκ hWu hWt farU0
      farU1 farT0 farT1 far1 hfl hfv hfn hfd hfc pf lf uf hKd hK hkd hκb heb hFb farb hS hg1 hA0
      hB0 hctr hr0 cut hgap hi)

/-- All hypotheses of `combined_centre_paid` other than `i ≤ Nm`, the identification `eRu` of
the untwisted list and the bound `twisted` of the twisted root sum at the last centre, as one
formula (in the order of the hypotheses of `combined_centre_paid`, then `eRu`, `twisted`). -/
def continuationStage (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' : PTm n)
    (q' J' k' kp' Btn Btd : PTm n) : Fm PTm n :=
  (source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)) ⋏ (
  (source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x)) ⋏ (
  (le (scalarAt g.gridClock x) (scalarAt s₀.logMin x)) ⋏ (
  (guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x) ⋏ (
  (guardRows (fixedGrid g s₀)
      (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M) (nodeWindow g s₀ c T P x) x) ⋏ (
  (le (Ag+(Am+Ap)) A) ⋏ (
  (headedPathInputs (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram)
      (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headNegWeight g s₀ c T P)
      (headArgument g s₀ c T P) (headCount g s₀) (anchorFamily κa (scheduleScalar κa lam0 Rk pk))
      (constantCap c) (contSlack g c) Ag Ap Am A Ah b (scalarAt T x) (scalarAt P x) x) ⋏ (
  (chartOverlap
      (truncatedProduct
        (headedTable
          (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ zero)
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
        (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (scalarAt T x)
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
  (polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw) ⋏ (
  (inst1 q0 x ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst1 r0 x))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst1 r0 x))) ⋏ (
  (κ ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x)))) ⋏ (
  (weightsFrom (inst1 Wu x) (inst1 Ru x) (reciprocal f) (inst1 r0 x)
      (length (inst1 Ru x))) ⋏ (
  (weightsFrom (inst1 Wt x) (inst1 Rt x) (qnegative (reciprocal f)) (inst1 r0 x)
      (length (inst1 Rt x))) ⋏ (
  (factorsApart (inst1 Ru x) (inst1 r0 x) e F) ⋏ (
  (factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F) ⋏ (
  (factorsApart (inst1 Rt x) (inst1 r0 x) e F) ⋏ (
  (factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F) ⋏ (
  (lower (qsub (inst2 ctr (scalarAt T x) x) (chartOne (inst1 r0 x))) e F) ⋏ (
  (le one fl) ⋏ (
  (le one fv) ⋏ (
  (le one fn) ⋏ (
  (le one fd) ⋏ (
  (canonical f) ⋏ (
  (positive f) ⋏ (
  (lower f fl fv) ⋏ (
  (bounded f fn fd) ⋏ (
  (le one Kd) ⋏ (
  (bounded (inst1 K x) Kn Kd) ⋏ (
  (le one kd) ⋏ (
  (bounded κ kn kd) ⋏ (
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
  (le (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw)
      (e*pw J (succ (lastDegree T P x)))) ⋏ (
  (le (inst1 Sm y) (N1*gm)) ⋏ (
  (le (inst1 (headCount g s₀) x*(headCap g s₀ x*Kc)*Bmd')
      (Bmn'*nodeDen g x)) ⋏ (
  (inst1 Ru x ≐ append (untwistedRoots q' J' k') (PrincipalTaylorSplit.roots q' J' kp')) ⋏ (
  (bounded (rootSum (inst1 Rt x) (length (inst1 Rt x))
      (inst2 ctr (scalarAt T x) x)) Btn Btd))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- **One mesh point: the hypotheses of the continuation with the datum `X(i, y)` give
`modelStage` with the constant fixed before the mesh.** -/
theorem model_stage_of_continuation (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (X : PTm 2) (y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' q' J' k' kp' Btn Btd : PTm n)
    (hi : Γ ⊢[PRAAx] le i Nm)
    (h : Γ ⊢[PRAAx] continuationStage
      g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 (inst2 X i y) y Ag Ap Am A
      Ah b R Af AhT κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk N1 Bmn'
      Bmd' q' J' k' kp' Btn Btd) :
    Γ ⊢[PRAAx] modelStage (meshPoint Jm Sm a0) (datumList Ru X) (datumList Rt X)
      (datumCentre ctr T X) q' J' k' kp' (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
      (segmentDen Kd kd fl A0 eb Bmd' fd) Btn Btd i y := by
  unfold continuationStage at h
  ipra_rcases h as ⟨srcF, srcG, clock, unitAtNodes, scalar, hA, path, overlap, hu, hv, hw, final,
    rest1⟩
  ipra_rcases rest1 as ⟨room, hT, margin, hc1, hR, capFT, capHT, hExt, kcap, hneg, hRk, hBk, rest2⟩
  ipra_rcases rest2 as ⟨hrate, hp, lam0Pos, hll, hld, lamLower, he, hF, hJ, hcan, far, bnd, rest3⟩
  ipra_rcases rest3 as ⟨hq0, hκ, hWu, hWt, farU0, farU1, farT0, farT1, far1, hfl, hfv, hfn, rest4⟩
  ipra_rcases rest4 as ⟨hfd, hfc, pf, lf, uf, hKd, hK, hkd, hκb, heb, hFb, farb, rest5⟩
  ipra_rcases rest5 as ⟨hS, hg1, hA0, hB0, hctr, hr0, cut, hgap, p1, p2, hratio, hBm, eRu, twisted⟩
  unfold modelStage
  rw [datum_list_at, datum_list_at, datum_centre_at]
  exact .andI (.andI eRu hctr)
    (.andI
      (combined_centre_paid
        g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 (inst2 X i y) y Ag Ap Am A
        Ah b R Af AhT κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk N1
        Bmn' Bmd' srcF srcG clock unitAtNodes scalar hA path overlap hu hv hw final room hT margin
        hc1 hR capFT capHT hExt kcap hneg hRk hBk hrate hp lam0Pos hll hld lamLower he hF hJ hcan
        far bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hfl hfv hfn hfd hfc pf lf uf hKd hK hkd
        hκb heb hFb farb hS hg1 hA0 hB0 hctr hr0 cut hgap hi p1 p2 hratio hBm)
      twisted)

/-- **The hypotheses of the continuations that end at the mesh points.** For every `i < Nm`: the
margins of the product table at all `j ≤ i` give `continuationStage` at the `i`-th mesh point, for
the continuation with the datum `X(i, y)`. -/
def continuationSchema (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (μm δm : PTm 2) (q k kp : PTm 1)
    (X Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld Kc Ak Bk : PTm 2)
    (Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q Jm k kp)
      (succ (count q))) (meshPoint Jm Sm a0)) μm δm (var 0) (Syn.shift y) ⟶
    continuationStage
      g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0
      (inst2 X (var 0) (Syn.shift y)) (Syn.shift y) (inst2 Ag (var 0) (Syn.shift y))
      (inst2 Ap (var 0) (Syn.shift y)) (inst2 Am (var 0) (Syn.shift y))
      (inst2 A (var 0) (Syn.shift y)) (inst2 Ah (var 0) (Syn.shift y))
      (inst2 b (var 0) (Syn.shift y)) (inst2 R (var 0) (Syn.shift y))
      (inst2 Af (var 0) (Syn.shift y)) (inst2 AhT (var 0) (Syn.shift y))
      (inst2 κ (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift y))
      (inst2 e (var 0) (Syn.shift y)) (inst2 F (var 0) (Syn.shift y))
      (inst2 Mw (var 0) (Syn.shift y)) (inst2 J (var 0) (Syn.shift y))
      (inst2 ll (var 0) (Syn.shift y)) (inst2 ld (var 0) (Syn.shift y))
      (inst2 Kc (var 0) (Syn.shift y)) (Syn.shift Kn) (Syn.shift Kd) (Syn.shift kn) (Syn.shift kd)
      (Syn.shift fl) (Syn.shift fv) (Syn.shift fn) (Syn.shift fd) (Syn.shift Nm) (var 0)
      (Syn.shift gm) (Syn.shift A0) (Syn.shift B0) (Syn.shift eb) (Syn.shift Fb)
      (inst2 Ak (var 0) (Syn.shift y)) (inst2 Bk (var 0) (Syn.shift y)) (Syn.shift N1)
      (Syn.shift Bmn') (Syn.shift Bmd') (inst1 q (Syn.shift y)) (inst1 Jm (Syn.shift y))
      (inst1 k (Syn.shift y)) (inst1 kp (Syn.shift y)) (Syn.shift Btn) (Syn.shift Btd))

/-- **`modelSchema` with the constant fixed before the mesh, from the hypotheses of the
continuations that end at the mesh points.** -/
theorem model_schema_of_continuation (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (μm δm : PTm 2) (q k kp : PTm 1)
    (X Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld Kc Ak Bk : PTm 2)
    (Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y : PTm n)
    (H : Γ ⊢[PRAAx] continuationSchema
      g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 μm δm q k kp X Ag Ap Am A Ah
      b R Af AhT κ f e F Mw J ll ld Kc Ak Bk Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd'
      Btn Btd Nm y) :
    Γ ⊢[PRAAx] modelSchema (meshPoint Jm Sm a0) (datumList Ru X) (datumList Rt X)
      (datumCentre ctr T X) μm δm q Jm k kp (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
      (segmentDen Kd kd fl A0 eb Bmd' fd) Btn Btd Nm y := by
  unfold continuationSchema at H
  unfold modelSchema
  refine schema_mono H (.impI ?_)
  simpa only [Syn.shift, PTm.subst_mul, PTm.subst_add, PTm.subst_succ, PTm.subst_zero, two, one]
    using model_stage_of_continuation
      g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 X (Syn.shift y)
      (inst2 Ag (var 0) (Syn.shift y)) (inst2 Ap (var 0) (Syn.shift y))
      (inst2 Am (var 0) (Syn.shift y)) (inst2 A (var 0) (Syn.shift y))
      (inst2 Ah (var 0) (Syn.shift y)) (inst2 b (var 0) (Syn.shift y))
      (inst2 R (var 0) (Syn.shift y)) (inst2 Af (var 0) (Syn.shift y))
      (inst2 AhT (var 0) (Syn.shift y)) (inst2 κ (var 0) (Syn.shift y))
      (inst2 f (var 0) (Syn.shift y)) (inst2 e (var 0) (Syn.shift y)) (inst2 F (var 0) (Syn.shift y))
      (inst2 Mw (var 0) (Syn.shift y)) (inst2 J (var 0) (Syn.shift y))
      (inst2 ll (var 0) (Syn.shift y)) (inst2 ld (var 0) (Syn.shift y))
      (inst2 Kc (var 0) (Syn.shift y)) (Syn.shift Kn) (Syn.shift Kd) (Syn.shift kn) (Syn.shift kd)
      (Syn.shift fl) (Syn.shift fv) (Syn.shift fn) (Syn.shift fd) (Syn.shift Nm) (var 0)
      (Syn.shift gm) (Syn.shift A0) (Syn.shift B0) (Syn.shift eb) (Syn.shift Fb)
      (inst2 Ak (var 0) (Syn.shift y)) (inst2 Bk (var 0) (Syn.shift y)) (Syn.shift N1)
      (Syn.shift Bmn') (Syn.shift Bmd') (inst1 q (Syn.shift y)) (inst1 Jm (Syn.shift y))
      (inst1 k (Syn.shift y)) (inst1 kp (Syn.shift y)) (Syn.shift Btn) (Syn.shift Btd)
      (le_of_lt Prf.hyp1.wk) Prf.hyp0

/-- **The margin on the real mesh from the hypotheses of the continuations that end at the mesh
points.** -/
theorem real_segment_margin_continuation (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (q k kp a D Gn B Ek : PTm 1)
    (X Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld Kc Ak Bk : PTm 2)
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
    (H : Γ ⊢[PRAAx] continuationSchema
      g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0
      (closedNum a D (transferNum (succ (count q)) one Sm (closeNum (num 8) q Jm B) Ek Gn Sm)
        (transferDen Sm Ek Sm) (num 8) one Sm (pw (charCap q Jm) (succ (count q))))
      (closedDen D (transferDen Sm Ek Sm) Sm) q k kp
      X Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld Kc Ak Bk Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb
      N1 Bmn' Bmd' Btn Btd Nm y) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q y) (inst1 Jm y) (inst1 k y) (inst1 kp y))
        (inst2 (meshPoint Jm Sm a0) j y)) (inst1 a y)
      (inst1 D y*(two*pw two (two*succ (inst1 Gn y)))) :=
  real_segment_margin_model q Jm k kp a D Gn B Ek Sm a0 (datumList Ru X) (datumList Rt X)
    (datumCentre ctr T X) Nm y j t (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
    (segmentDen Kd kd fl A0 eb Bmd' fd) Btn Btd hj hq hk hsp hD hEk hB ha eS ht hNmS cut hr start hEk1
    hEk2 hBfloor small hEkN
    (segment_den_positive Kd kd fl A0 eb Bmd' fd hKd hkd hfl hA0 heb hBmd hfd) hBt hG
    (model_schema_of_continuation
      g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 _ _ q k kp X Ag Ap Am A Ah b
      R Af AhT κ f e F Mw J ll ld Kc Ak Bk Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn
      Btd Nm y H)

#print axioms mesh_barrier_fixed
#print axioms combined_centre_paid
#print axioms model_stage_of_continuation
#print axioms model_schema_of_continuation
#print axioms real_segment_margin_continuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentContinuationJoin
