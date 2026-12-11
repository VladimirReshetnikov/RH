import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentContinuationJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityFreeHeaded

/-!
# The continuations that end at the mesh points, without the scalar inequality at the nodes

Notation of `SegmentContinuationCentre` and `SegmentContinuationJoin`. Their theorems take the
node-wise guards

  `unitAtNodes : guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x`,
  `scalar : guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
     (nodeWindow g s₀ c T P x) x`

and the second source guard `srcG`, and only pass the three down to
`PositivityBoundHeaded.headed_centre_upper`, where they serve the positivity of the node density
alone (`PositivityFreeNode.node_density_window_free`). Here the chain is restated on
`PositivityFreeHeaded.headed_centre_upper_free`: no `unitAtNodes`, no `scalar`, no `srcG`, and no
program `M` (it occurs only in the two guards). Every other hypothesis and every conclusion is
copied unchanged, in the same order; the proofs are those of the originals.

## Results

* `combined_centre_upper_of_lower_free`: `SegmentContinuationCentre.combined_centre_upper_of_lower`;
* `combined_centre_paid_free`: `SegmentContinuationJoin.combined_centre_paid` (the constant
  `segmentNum/segmentDen` is that of `SegmentContinuationJoin`);
* `continuationStageFree`: `SegmentContinuationJoin.continuationStage` without the three conjuncts
  `srcG`, `unitAtNodes`, `scalar` (71 conjuncts instead of 74, in the same order);
* `model_stage_of_continuation_free`, `continuationSchemaFree`,
  `model_schema_of_continuation_free`, `real_segment_margin_continuation_free`: the counterparts of
  `model_stage_of_continuation`, `continuationSchema`, `model_schema_of_continuation`,
  `real_segment_margin_continuation`;
* `stage_free_of_stage`, `schema_free_of_schema`: `continuationStage` gives `continuationStageFree`
  and `continuationSchema` gives `continuationSchemaFree` (the three conjuncts are dropped), so the
  new hypothesis is the weaker one.

Not proved here: `continuationSchemaFree` itself, i.e. each of the 71 conjuncts at every mesh point,
and in `real_segment_margin_continuation_free` the hypotheses of the original other than the schema.
Among the conjuncts is the starting agreement `overlap` of every continuation, unchanged; nothing
here says how it is obtained. `combined_centre_upper` and `combined_centre_upper_half` of
`SegmentContinuationCentre` are not restated.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeSegment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical qmul)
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
open NodeJoinGrid (nodeExp)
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
open PositivityBoundAbstract (upperNum upperDen)
open PositivityBoundHeaded (headedErrorNum headedErrorDen cont_head_positive headed_centre_upper)
open HeadCapRange (headCap)
open HeadCapRows (head_neg_rows head_arg_rows)
open ExplicitPartRegular (regularNum regularDen regular_den_positive)
open ExplicitPartMesh (mesh_regular_bounded mesh_weight_positive mesh_weight_lower)
open RealSegmentMesh (meshPoint)
open AnchorScalarLower (lowerNum lowerDen halfDen lower_num_positive lower_den_positive
  half_den_positive last_anchor_positive last_anchor_lower last_anchor_lower_half)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical qmul evaluate)
open PositivityBoundHeaded (headedErrorNum headedErrorDen headed_error_den_positive)
open ExplicitPartRegular (regularNum regularDen)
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
open SegmentContinuationConstant (paidNum paidDen regular_upper)
open SegmentContinuationSchema (datumList datumCentre datum_list_at datum_centre_at schema_mono)
open QuadraticRightBoxGrid (centeredVertex)
open ExplicitPartMesh (mesh_barrier_lower)
open GaussianRationalLowerOrder (lower_mono)
open SegmentContinuationJoin (segmentNum segmentDen segment_den_positive continuationStage
  continuationSchema)
open PositivityFreeHeaded (headed_centre_upper_free)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The one-sided bound at a mesh point -/

/-- **The one-sided bound of the untwisted root sum at a mesh point of the real segment**: the last
centre of the headed continuation with the head of the continuation, the scheduled anchor scalar
and the explicit part at the mesh point, for any lower bound `ll/ld` of the anchor value. -/
theorem combined_centre_upper_of_lower_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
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
    (hgap : Γ ⊢[PRAAx] le (inst1 a0 y+gm) (inst1 Sm y)) (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] upper
      (fstT (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr (scalarAt T x) x)))
      (fstT (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)))
      (upperNum (headedErrorNum T P x Af AhT) (headedErrorDen T P x)
        ll ld
        (inst1 (headCount g s₀) x*(headCap g s₀ x*Kc)) (nodeDen g x)
        (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw) (e*pw J (succ (lastDegree T P x))) fn
        (regularNum Kn Kd kn kd fl fv A0 B0 gm (inst1 Sm y) eb Fb) (regularDen Kd kd fl A0 gm eb))
      (upperDen (headedErrorDen T P x) ll (nodeDen g x)
        (e*pw J (succ (lastDegree T P x))) fd (regularDen Kd kd fl A0 gm eb)) :=
  headed_centre_upper_free g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa ctr (scheduleScalar κa lam0 Rk pk)
    (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headNegWeight g s₀ c T P)
    (headArgument g s₀ c T P) (headCount g s₀) x Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld
    (scalarAt g.shiftNumerator x*succ (scalarAt (nodeExp g s₀) x)) (headCap g s₀ x*Kc) (nodeDen g x)
    fd fn (regularNum Kn Kd kn kd fl fv A0 B0 gm (inst1 Sm y) eb Fb) (regularDen Kd kd fl A0 gm eb)
    srcF clock hA path overlap hu hv hw final room hT margin hc1 hR capFT
    capHT
    (cont_head_positive g s₀ c T P (scalarAt T x) x srcF clock hv).andE₁
    (cont_head_positive g s₀ c T P (scalarAt T x) x srcF clock hv).andE₂
    (by ipra_pos)
    (head_neg_rows g s₀ c T P (scalarAt T x) x Kc srcF clock hExt kcap)
    (head_arg_rows g s₀ c T P (scalarAt T x) x hv)
    hll hld (last_anchor_positive κa lam0 Rk pk T P x Ak Bk hneg hRk hBk hrate hp lam0Pos) lamLower
    he hF hJ hcan far bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hfd hfn
    (regular_den_positive Kd kd fl A0 gm eb hKd hkd hfl hA0 hg1 heb)
    (mesh_regular_bounded Jm Sm a0 Nm i y (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0
      (inst1 K x) (inst1 rb x) κ f Kn Kd kn kd fl fv eb Fb hS hg1 hA0 hB0 hKd hkd hfl hfv
      heb hFb hctr hr0 cut hgap hi lf farb hK hκb)
    (mesh_weight_positive Jm Sm a0 Nm i y (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 f fl
      fv hS hg1 hA0 hB0 hfl hfv hctr hr0 cut hgap hi hfc pf lf)
    (mesh_weight_lower Jm Sm a0 Nm i y (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 f fl fv
      fn fd hS hg1 hA0 hB0 hfl hfv hfn hfd hctr hr0 cut hgap hi lf uf)

/-! ### The constant fixed before the mesh, the stage and the schema -/

/-- **The one-sided bound of the untwisted root sum at a mesh point of the real segment, with
the constant fixed before the mesh.** -/
theorem combined_centre_paid_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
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
    (combined_centre_upper_of_lower_free
      g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 x y Ag Ap Am A Ah b R Af AhT
      κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk srcF clock
      hA path overlap hu hv hw final room hT margin hc1 hR capFT capHT hExt kcap
      hneg hRk hBk hrate hp lam0Pos hll hld lamLower he hF hJ hcan far bnd hq0 hκ hWu hWt farU0
      farU1 farT0 farT1 far1 hfl hfv hfn hfd hfc pf lf uf hKd hK hkd hκb heb hFb farb hS hg1 hA0
      hB0 hctr hr0 cut hgap hi)

/-- All hypotheses of `combined_centre_paid_free` other than `i ≤ Nm`, the identification `eRu` of
the untwisted list and the bound `twisted` of the twisted root sum at the last centre, as one
formula (in the order of the hypotheses of `combined_centre_paid_free`, then `eRu`, `twisted`). -/
def continuationStageFree (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' : PTm n)
    (q' J' k' kp' Btn Btd : PTm n) : Fm PTm n :=
  (source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)) ⋏ (
  (le (scalarAt g.gridClock x) (scalarAt s₀.logMin x)) ⋏ (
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
      (inst2 ctr (scalarAt T x) x)) Btn Btd)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- **One mesh point: the hypotheses of the continuation with the datum `X(i, y)` give
`modelStage` with the constant fixed before the mesh.** -/
theorem model_stage_of_continuation_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (X : PTm 2) (y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' q' J' k' kp' Btn Btd : PTm n)
    (hi : Γ ⊢[PRAAx] le i Nm)
    (h : Γ ⊢[PRAAx] continuationStageFree
      g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 (inst2 X i y) y Ag Ap Am A
      Ah b R Af AhT κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk N1 Bmn'
      Bmd' q' J' k' kp' Btn Btd) :
    Γ ⊢[PRAAx] modelStage (meshPoint Jm Sm a0) (datumList Ru X) (datumList Rt X)
      (datumCentre ctr T X) q' J' k' kp' (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
      (segmentDen Kd kd fl A0 eb Bmd' fd) Btn Btd i y := by
  unfold continuationStageFree at h
  have srcF := h.andE₁
  have r1 := h.andE₂
  have clock := r1.andE₁
  have r2 := r1.andE₂
  have hA := r2.andE₁
  have r3 := r2.andE₂
  have path := r3.andE₁
  have r4 := r3.andE₂
  have overlap := r4.andE₁
  have r5 := r4.andE₂
  have hu := r5.andE₁
  have r6 := r5.andE₂
  have hv := r6.andE₁
  have r7 := r6.andE₂
  have hw := r7.andE₁
  have r8 := r7.andE₂
  have final := r8.andE₁
  have r9 := r8.andE₂
  have room := r9.andE₁
  have r10 := r9.andE₂
  have hT := r10.andE₁
  have r11 := r10.andE₂
  have margin := r11.andE₁
  have r12 := r11.andE₂
  have hc1 := r12.andE₁
  have r13 := r12.andE₂
  have hR := r13.andE₁
  have r14 := r13.andE₂
  have capFT := r14.andE₁
  have r15 := r14.andE₂
  have capHT := r15.andE₁
  have r16 := r15.andE₂
  have hExt := r16.andE₁
  have r17 := r16.andE₂
  have kcap := r17.andE₁
  have r18 := r17.andE₂
  have hneg := r18.andE₁
  have r19 := r18.andE₂
  have hRk := r19.andE₁
  have r20 := r19.andE₂
  have hBk := r20.andE₁
  have r21 := r20.andE₂
  have hrate := r21.andE₁
  have r22 := r21.andE₂
  have hp := r22.andE₁
  have r23 := r22.andE₂
  have lam0Pos := r23.andE₁
  have r24 := r23.andE₂
  have hll := r24.andE₁
  have r25 := r24.andE₂
  have hld := r25.andE₁
  have r26 := r25.andE₂
  have lamLower := r26.andE₁
  have r27 := r26.andE₂
  have he := r27.andE₁
  have r28 := r27.andE₂
  have hF := r28.andE₁
  have r29 := r28.andE₂
  have hJ := r29.andE₁
  have r30 := r29.andE₂
  have hcan := r30.andE₁
  have r31 := r30.andE₂
  have far := r31.andE₁
  have r32 := r31.andE₂
  have bnd := r32.andE₁
  have r33 := r32.andE₂
  have hq0 := r33.andE₁
  have r34 := r33.andE₂
  have hκ := r34.andE₁
  have r35 := r34.andE₂
  have hWu := r35.andE₁
  have r36 := r35.andE₂
  have hWt := r36.andE₁
  have r37 := r36.andE₂
  have farU0 := r37.andE₁
  have r38 := r37.andE₂
  have farU1 := r38.andE₁
  have r39 := r38.andE₂
  have farT0 := r39.andE₁
  have r40 := r39.andE₂
  have farT1 := r40.andE₁
  have r41 := r40.andE₂
  have far1 := r41.andE₁
  have r42 := r41.andE₂
  have hfl := r42.andE₁
  have r43 := r42.andE₂
  have hfv := r43.andE₁
  have r44 := r43.andE₂
  have hfn := r44.andE₁
  have r45 := r44.andE₂
  have hfd := r45.andE₁
  have r46 := r45.andE₂
  have hfc := r46.andE₁
  have r47 := r46.andE₂
  have pf := r47.andE₁
  have r48 := r47.andE₂
  have lf := r48.andE₁
  have r49 := r48.andE₂
  have uf := r49.andE₁
  have r50 := r49.andE₂
  have hKd := r50.andE₁
  have r51 := r50.andE₂
  have hK := r51.andE₁
  have r52 := r51.andE₂
  have hkd := r52.andE₁
  have r53 := r52.andE₂
  have hκb := r53.andE₁
  have r54 := r53.andE₂
  have heb := r54.andE₁
  have r55 := r54.andE₂
  have hFb := r55.andE₁
  have r56 := r55.andE₂
  have farb := r56.andE₁
  have r57 := r56.andE₂
  have hS := r57.andE₁
  have r58 := r57.andE₂
  have hg1 := r58.andE₁
  have r59 := r58.andE₂
  have hA0 := r59.andE₁
  have r60 := r59.andE₂
  have hB0 := r60.andE₁
  have r61 := r60.andE₂
  have hctr := r61.andE₁
  have r62 := r61.andE₂
  have hr0 := r62.andE₁
  have r63 := r62.andE₂
  have cut := r63.andE₁
  have r64 := r63.andE₂
  have hgap := r64.andE₁
  have r65 := r64.andE₂
  have p1 := r65.andE₁
  have r66 := r65.andE₂
  have p2 := r66.andE₁
  have r67 := r66.andE₂
  have hratio := r67.andE₁
  have r68 := r67.andE₂
  have hBm := r68.andE₁
  have r69 := r68.andE₂
  have eRu := r69.andE₁
  have twisted := r69.andE₂
  unfold modelStage
  rw [datum_list_at, datum_list_at, datum_centre_at]
  exact .andI (.andI eRu hctr)
    (.andI
      (combined_centre_paid_free
        g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 (inst2 X i y) y Ag Ap Am A
        Ah b R Af AhT κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk N1
        Bmn' Bmd' srcF clock hA path overlap hu hv hw final room hT margin
        hc1 hR capFT capHT hExt kcap hneg hRk hBk hrate hp lam0Pos hll hld lamLower he hF hJ hcan
        far bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hfl hfv hfn hfd hfc pf lf uf hKd hK hkd
        hκb heb hFb farb hS hg1 hA0 hB0 hctr hr0 cut hgap hi p1 p2 hratio hBm)
      twisted)

/-- **The hypotheses of the continuations that end at the mesh points.** For every `i < Nm`: the
margins of the product table at all `j ≤ i` give `continuationStageFree` at the `i`-th mesh point, for
the continuation with the datum `X(i, y)`. -/
def continuationSchemaFree (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (μm δm : PTm 2) (q k kp : PTm 1)
    (X Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld Kc Ak Bk : PTm 2)
    (Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    allBelow (tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q Jm k kp)
      (succ (count q))) (meshPoint Jm Sm a0)) μm δm (var 0) (Syn.shift y) ⟶
    continuationStageFree
      g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0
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
theorem model_schema_of_continuation_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (μm δm : PTm 2) (q k kp : PTm 1)
    (X Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld Kc Ak Bk : PTm 2)
    (Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y : PTm n)
    (H : Γ ⊢[PRAAx] continuationSchemaFree
      g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 μm δm q k kp X Ag Ap Am A Ah
      b R Af AhT κ f e F Mw J ll ld Kc Ak Bk Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd'
      Btn Btd Nm y) :
    Γ ⊢[PRAAx] modelSchema (meshPoint Jm Sm a0) (datumList Ru X) (datumList Rt X)
      (datumCentre ctr T X) μm δm q Jm k kp (segmentNum Kn Kd kn kd fl fv A0 B0 N1 eb Fb Bmn' Bmd' fn)
      (segmentDen Kd kd fl A0 eb Bmd' fd) Btn Btd Nm y := by
  unfold continuationSchemaFree at H
  unfold modelSchema
  refine schema_mono H (.impI ?_)
  simpa only [Syn.shift, PTm.subst_mul, PTm.subst_add, PTm.subst_succ, PTm.subst_zero, two, one]
    using model_stage_of_continuation_free
      g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 X (Syn.shift y)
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
theorem real_segment_margin_continuation_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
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
    (H : Γ ⊢[PRAAx] continuationSchemaFree
      g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0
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
    (model_schema_of_continuation_free
      g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 _ _ q k kp X Ag Ap Am A Ah b
      R Af AhT κ f e F Mw J ll ld Kc Ak Bk Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn
      Btd Nm y H)

/-! ### The stage and the schema with the scalar inequality give those without it -/

/-- **`continuationStage` gives `continuationStageFree`**: the conjuncts `srcG`, `unitAtNodes`,
`scalar` (the second, fourth and fifth) are dropped. -/
theorem stage_free_of_stage (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
    (N1 Bmn' Bmd' : PTm n)
    (q' J' k' kp' Btn Btd : PTm n)
    (h : Γ ⊢[PRAAx] continuationStage
      g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 x y Ag Ap Am A
      Ah b R Af AhT κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk N1 Bmn'
      Bmd' q' J' k' kp' Btn Btd) :
    Γ ⊢[PRAAx] continuationStageFree
      g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 x y Ag Ap Am A
      Ah b R Af AhT κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk N1 Bmn'
      Bmd' q' J' k' kp' Btn Btd := by
  unfold continuationStage at h
  unfold continuationStageFree
  exact .andI h.andE₁ (.andI h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂)

/-- **`continuationSchema` gives `continuationSchemaFree`.** -/
theorem schema_free_of_schema (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (μm δm : PTm 2) (q k kp : PTm 1)
    (X Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld Kc Ak Bk : PTm 2)
    (Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd' Btn Btd Nm y : PTm n)
    (H : Γ ⊢[PRAAx] continuationSchema
      g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 μm δm q k kp X Ag Ap Am A Ah
      b R Af AhT κ f e F Mw J ll ld Kc Ak Bk Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd'
      Btn Btd Nm y) :
    Γ ⊢[PRAAx] continuationSchemaFree
      g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0 μm δm q k kp X Ag Ap Am A Ah
      b R Af AhT κ f e F Mw J ll ld Kc Ak Bk Kn Kd kn kd fl fv fn fd gm A0 B0 eb Fb N1 Bmn' Bmd'
      Btn Btd Nm y := by
  unfold continuationSchema at H
  unfold continuationSchemaFree
  exact schema_mono H (.impI (stage_free_of_stage (M := M) (h := Prf.hyp0)))

#print axioms combined_centre_upper_of_lower_free
#print axioms combined_centre_paid_free
#print axioms model_stage_of_continuation_free
#print axioms model_schema_of_continuation_free
#print axioms real_segment_margin_continuation_free
#print axioms stage_free_of_stage
#print axioms schema_free_of_schema

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeSegment
