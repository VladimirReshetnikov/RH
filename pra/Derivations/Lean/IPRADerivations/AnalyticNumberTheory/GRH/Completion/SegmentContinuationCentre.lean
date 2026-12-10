import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadCapUpper
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartHeaded
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorScalarLower

/-!
# The one-sided bound at a mesh point of the real segment: the three discharges at once

`PositivityBoundHeaded.headed_centre_upper` is specialised separately by
`HeadCapUpper.capped_centre_upper` (the head of the continuation),
`ExplicitPartHeaded.headed_centre_upper_mesh` (the explicit part at a point of the mesh of the real
segment) and `AnchorScalarLower.last_anchor_*` (the scheduled anchor scalar). Here the three are
applied together.

## Notation

`x` is the datum of the continuation (the programs `T`, `P`, `K`, `rb`, `q0`, `r0`, `Ru`, `Wu`,
`Rt`, `Wt`, `μ`, `κa`, `lam0`, `Rk`, `pk`, `ctr`, the grid `g` and the configuration `s₀` are read
at `x`), `T' = T(x)`, `d = lastDegree T P x`, `p = lastPrecision T P x`. **`y` is the datum of the
mesh**: the last centre is the mesh point of index `i`,

    `hctr : ctr(T', x) ≐ meshPoint Jm Sm a₀ (i, y)`,     `hr0 : r0(x) ≐ chartOrigin Jm(y)`,

and `x`, `y` are independent terms (in `ExplicitPartHeaded.headed_centre_upper_mesh` they are the
same term; a continuation that ends at the `i`-th mesh point has a datum that depends on `i`, while
the mesh is a program of the outer datum).

* the head: `wp = headPosWeight g s₀ c T P`, `wm = headNegWeight g s₀ c T P`,
  `ap = am = headArgument g s₀ c T P`, `Nh = headCount g s₀`;
* the anchor scalar: `lam = AnchorMixedScalars.scheduleScalar κa lam0 Rk pk` (the same `κa` as in
  `anchorFamily κa lam`), with the rate `κa(x)/2 = −Ak/Bk`;
* the explicit part: `S = Sm(y)`, the mesh between `A₀/B₀` and `1 − gm/S`; the separation of
  the centre from the barrier point `rb(x)` is a SEPARATE hypothesis
  `farb : |ctr(T', x) − rb(x)| ≥ eb/Fb` (for `eb/Fb = e/F` it is the third part of `far`; for a
  real barrier vertex of the mesh it is `ExplicitPartMesh.mesh_barrier_lower`). The common
  separation `e/F` of `far`, `far1`, `farU*`, `farT*` enters only the term `A/(e·J^(d+1))`. The
  bound `|K(x)| ≤ Kn/Kd` is a SEPARATE hypothesis `hK` as well (for `Kn/Kd = Mw/1` it is the third
  part of `bnd`, `ExplicitPartCentre.polar_bound_K`), so that the cap `Mw` of the weights, which
  is also asked to bound `q0` and the weights of the roots, enters only `A = polarRadius …`.

## Results

With `E₁ = headedErrorNum T P x Af AhT / headedErrorDen T P x = 2^-p + d·Af·AhT/2^(d+1)`,
`A = polarRadius Ru(x) Rt(x) F Mw`, `Bm = headCount(x)·(headCap g s₀ x·Kc)/nodeDen g x`,
`Bc = regularNum Kn Kd kn kd fl fv A₀ B₀ gm S eb Fb / regularDen Kd kd fl A₀ gm eb`
`   = Kn·Fb/(Kd·eb) + fv·B₀·S/(fl·A₀·gm) + kn·S/(kd·gm)`:

* `combined_centre_upper_of_lower`: for any lower bound `|lam(T', P', x)| ≥ ll/ld`,

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + A/(e·J^(d+1)) + Bc + Bm)·fn/fd`,

  `c = ctr(T', x)`, in the format `upper … (upperNum …) (upperDen …)` of
  `PositivityBoundAbstract`;
* `combined_centre_upper`: the same with `ll/ld = lowerNum pk l0n T' x / lowerDen Rk pk l0d T' x`
  `= (l0n/l0d)·((2^q − 1)/(2^q·3^R))^T'` (`AnchorScalarLower.last_anchor_lower`);
* `combined_centre_upper_half`: the same with `ll/ld = l0n / halfDen Rk l0d T' x`
  `= (l0n/l0d)·(2·3^R)^(-T')` (`last_anchor_lower_half`).

Discharged relative to `headed_centre_upper`: `posW`, `posA`, `hWd`, `rowsW`, `rowsA` (the head),
`lamPos` (and `lamLower`, `hll`, `hld` in the last two), `hkl`, `hkv`, `hBc`, `explicitPart`,
`weightPos`, `weightLower`.

Not proved here (explicit hypotheses): every other hypothesis of `headed_centre_upper`, unchanged,
and the hypotheses of the three discharges:
* the head: `hExt`, `kcap`;
* the anchor scalar: `hneg`, `hRk`, `hBk`, `hrate`, `hp`, `lam0Pos` (and `lam0Lower`, `hl0n`,
  `hl0d`, resp. `lamLower`, `hll`, `hld`);
* the number `f` (`hfl`, `hfv`, `hfn`, `hfd`, `hfc`, `pf`, `lf`, `uf`), the constants (`hKd`,
  `hK`, `hkd`, `hκb`), the barrier (`heb`, `hFb`, `farb`);
* the mesh: `hS`, `hg1`, `hA0`, `hB0`, `hctr`, `hr0`, `cut`, `hgap`, `hi`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentContinuationCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianCoefficientNameBounds (unit unit_positive)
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The one-sided bound of the untwisted root sum at a mesh point of the real segment**: the last
centre of the headed continuation with the head of the continuation, the scheduled anchor scalar
and the explicit part at the mesh point, for any lower bound `ll/ld` of the anchor value. -/
theorem combined_centre_upper_of_lower (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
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
  headed_centre_upper g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa ctr (scheduleScalar κa lam0 Rk pk)
    (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headNegWeight g s₀ c T P)
    (headArgument g s₀ c T P) (headCount g s₀) x Ag Ap Am A Ah b R Af AhT κ f e F Mw J ll ld
    (scalarAt g.shiftNumerator x*succ (scalarAt (nodeExp g s₀) x)) (headCap g s₀ x*Kc) (nodeDen g x)
    fd fn (regularNum Kn Kd kn kd fl fv A0 B0 gm (inst1 Sm y) eb Fb) (regularDen Kd kd fl A0 gm eb)
    srcF srcG clock unitAtNodes scalar hA path overlap hu hv hw final room hT margin hc1 hR capFT
    capHT
    (cont_head_positive g s₀ c T P (scalarAt T x) x srcF clock hv).andE₁
    (cont_head_positive g s₀ c T P (scalarAt T x) x srcF clock hv).andE₂
    (unit_positive _)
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

/-- **The combined bound with the lower bound `(l0n/l0d)·((2^q − 1)/(2^q·3^R))^T'` of the anchor
value** (`AnchorScalarLower.last_anchor_lower`), `R = Rk(x)`, `q = pk(x)`, `T' = T(x)`. -/
theorem combined_centre_upper (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J l0n l0d Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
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
    (hl0n : Γ ⊢[PRAAx] le one l0n) (hl0d : Γ ⊢[PRAAx] le one l0d)
    (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d)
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
        (lowerNum pk l0n (scalarAt T x) x) (lowerDen Rk pk l0d (scalarAt T x) x)
        (inst1 (headCount g s₀) x*(headCap g s₀ x*Kc)) (nodeDen g x)
        (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw) (e*pw J (succ (lastDegree T P x))) fn
        (regularNum Kn Kd kn kd fl fv A0 B0 gm (inst1 Sm y) eb Fb) (regularDen Kd kd fl A0 gm eb))
      (upperDen (headedErrorDen T P x) (lowerNum pk l0n (scalarAt T x) x) (nodeDen g x)
        (e*pw J (succ (lastDegree T P x))) fd (regularDen Kd kd fl A0 gm eb)) :=
  combined_centre_upper_of_lower g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0
    x y Ag Ap Am A Ah b R Af AhT κ f e F Mw J
    (lowerNum pk l0n (scalarAt T x) x) (lowerDen Rk pk l0d (scalarAt T x) x)
    Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk
    srcF srcG clock unitAtNodes scalar hA path overlap hu hv hw
    final room hT margin hc1 hR capFT capHT hExt kcap hneg hRk hBk hrate hp lam0Pos
    (lower_num_positive pk l0n (scalarAt T x) x hl0n hp)
    (lower_den_positive Rk pk l0d (scalarAt T x) x hl0d)
    (last_anchor_lower κa lam0 Rk pk T P x Ak Bk l0n l0d hneg hRk hBk hrate hl0d lam0Lower)
    he hF hJ hcan far bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hfl hfv hfn hfd hfc pf lf uf
    hKd hK hkd hκb heb hFb farb hS hg1 hA0 hB0 hctr hr0 cut hgap hi

/-- **The combined bound with the simplified lower bound `(l0n/l0d)·(2·3^R)^(-T')` of the anchor
value** (`AnchorScalarLower.last_anchor_lower_half`). -/
theorem combined_centre_upper_half (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J l0n l0d Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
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
    (hl0n : Γ ⊢[PRAAx] le one l0n) (hl0d : Γ ⊢[PRAAx] le one l0d)
    (lam0Lower : Γ ⊢[PRAAx] lower (inst1 lam0 x) l0n l0d)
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
        l0n (halfDen Rk l0d (scalarAt T x) x)
        (inst1 (headCount g s₀) x*(headCap g s₀ x*Kc)) (nodeDen g x)
        (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw) (e*pw J (succ (lastDegree T P x))) fn
        (regularNum Kn Kd kn kd fl fv A0 B0 gm (inst1 Sm y) eb Fb) (regularDen Kd kd fl A0 gm eb))
      (upperDen (headedErrorDen T P x) l0n (nodeDen g x)
        (e*pw J (succ (lastDegree T P x))) fd (regularDen Kd kd fl A0 gm eb)) :=
  combined_centre_upper_of_lower g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa lam0 Rk pk ctr Jm Sm a0
    x y Ag Ap Am A Ah b R Af AhT κ f e F Mw J
    l0n (halfDen Rk l0d (scalarAt T x) x)
    Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk
    srcF srcG clock unitAtNodes scalar hA path overlap hu hv hw
    final room hT margin hc1 hR capFT capHT hExt kcap hneg hRk hBk hrate hp lam0Pos
    hl0n (half_den_positive Rk l0d (scalarAt T x) x hl0d)
    (last_anchor_lower_half κa lam0 Rk pk T P x Ak Bk l0n l0d hneg hRk hBk hrate hp hl0d lam0Lower)
    he hF hJ hcan far bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hfl hfv hfn hfd hfc pf lf uf
    hKd hK hkd hκb heb hFb farb hS hg1 hA0 hB0 hctr hr0 cut hgap hi

#print axioms combined_centre_upper_of_lower
#print axioms combined_centre_upper
#print axioms combined_centre_upper_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SegmentContinuationCentre
