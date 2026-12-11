import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadCapRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorScalarLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeSegmentHeaded

/-!
# The one-sided bound at a mesh point of the real segment, for the model without partial fractions at `s = 0`: the three discharges at once

Notation of `SegmentContinuationCentre`: `x` is the datum of the continuation, `y` the datum of the
mesh, the last centre `c = ctr(T(x), x)` is the mesh point of index `i`,

    `hctr : ctr(T', x) ≐ meshPoint Jm Sm a₀ (i, y)`,     `hr0 : r0(x) ≐ chartOrigin Jm(y)`,

`d = lastDegree T P x`, `S = Sm(y)`. The base program of the continuation is
`ZeroFreeModelStage.zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram`.

## Results

* `zero_free_bounds_of_lower`: **`zeroFreeBounds K κ Ru Wu Rt Wt Mw` is produced** for
  `Wu = reducedList (−1/f) r0 Ru`, `Wt = reducedList (1/f) r0 Rt` from the bounds `|K| ≤ Kn/Kd`,
  `|κ| ≤ kn/kd`, `|f| ≥ fl/fv`, the separations `farU1`, `farT1` of the roots from `r1` and the
  three guards `Kn ≤ Mw·Kd`, `kn ≤ Mw·kd`, `fv·F ≤ Mw·e`
  (`ZeroFreeModelCentre.zero_free_bounds_of_apart` with `A = fv`);
* `zero_free_combined_centre_upper_of_lower`: the analogue of
  `PositivityFreeSegment.combined_centre_upper_of_lower_free`
  (`SegmentContinuationCentre.combined_centre_upper_of_lower`): with the head of the continuation,
  the scheduled anchor scalar `lam = scheduleScalar κa lam0 Rk pk` and the explicit part at the mesh
  point, for any lower bound `|lam(T', P', x)| ≥ ll/ld`,

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + N/(e·A₀·J^(d+1)) + Bc + Bm)·fn/fd`,

  `E₁ = headedErrorNum T P x Af AhT / headedErrorDen T P x`,
  `N = centreNum Ru(x) Rt(x) e F A₀ B₀ Mw = Mw·2F·A₀ + Mw·2B₀·e + B₀·polarRadius + 2B₀·polarCap`,
  `Bm = headCount(x)·(headCap g s₀ x·Kc)/nodeDen g x`,
  `Bc = regularNum Kn Kd kn kd fl fv A₀ B₀ gm S eb Fb / regularDen Kd kd fl A₀ gm eb`.

Discharged relative to `ZeroFreeSegmentHeaded.zero_free_headed_centre_upper_free`: the head
(`posW`, `posA`, `hWd`, `rowsW`, `rowsA`), `lamPos`, the explicit part (`hkl`, `hkv`, `hBc`,
`explicitPart`, `weightPos`, `weightLower`), and **the separation of the last centre from `r0`**:
`far0` with `e₀/F₀ = A₀/B₀` is the second part of `ExplicitPartMesh.mesh_real_point`, and
`1 ≤ e₀`, `1 ≤ F₀` are `hA0`, `hB0`.

Against `PositivityFreeSegment.combined_centre_upper_of_lower_free`: the base program is
`zeroFreeProgram`; `hq0`, `farU0`, `farT0`, `q0` are absent; `bnd` is `zeroFreeBounds`; `hWu`, `hWt`
are `reducedFrom`; `κ` is a program of the datum; no hypothesis is added. The term of the germ is
`N/(e·A₀·J^(d+1))` in place of `polarRadius/(e·J^(d+1))`.

Not proved here (explicit hypotheses of `zero_free_combined_centre_upper_of_lower`): every other
hypothesis of `zero_free_headed_centre_upper_free`, unchanged (`path`, `overlap`, the caps, `far`,
`bnd`, `hκ`, `hWu`, `hWt`, `farU1`, `farT1`, `far1`, …), and the hypotheses of the three discharges
(`hExt`, `kcap`; `hneg`, `hRk`, `hBk`, `hrate`, `hp`, `lam0Pos`, `lamLower`, `hll`, `hld`; the number
`f`, `hKd`, `hK`, `hkd`, `hκb`, `heb`, `hFb`, `farb`; the mesh). The variants with the lower bound
of the anchor value discharged (`combined_centre_upper`, `combined_centre_upper_half`) are not
restated.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeSegmentCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical qmul)
open GaussianRationalMetric (bounded qsub qnegative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower inverse_bound)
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
open BlockNodesGuard (blockFloor)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open AnchoredChainGrid (anchoredStage)
open DensityUpperMass (kernelCap)
open NodeJoinGrid (nodeExp)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeStageOne)
open AnchorGermProduct (truncatedProduct)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open WeightedContourRH (chartOrigin)
open ReferenceModelAlgebra (logMean)
open PoleSumChart (polarApart)
open PoleSumAnchor (anchorFamily)
open AnchorMixedScalars (scheduleScalar)
open HeadGermFactor (headedTable)
open HeadGermStage (headedPathInputs)
open HeadGermNodes (headGrid headPosWeight headNegWeight headArgument headCount)
open HeadGermCentre (lastDegree)
open PositivityBoundAbstract (upperNum upperDen)
open PositivityBoundHeaded (headedErrorNum headedErrorDen cont_head_positive)
open HeadCapRange (headCap)
open HeadCapRows (head_neg_rows head_arg_rows)
open ExplicitPartRegular (regularNum regularDen regular_den_positive)
open ExplicitPartMesh (mesh_real_point mesh_regular_bounded mesh_weight_positive mesh_weight_lower)
open RealSegmentMesh (meshPoint)
open AnchorScalarLower (last_anchor_positive)
open ZeroFreeModelAlgebra (reducedFrom)
open ZeroFreeModelChart (zeroFreeBounds centreNum)
open ZeroFreeModelWeights (reducedList)
open ZeroFreeModelStage (zeroFreeProgram)
open ZeroFreeModelCentre (zero_free_bounds_of_apart)
open ZeroFreeSegmentHeaded (zero_free_headed_centre_upper_free)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The bounds of the model, produced -/

/-- **`zeroFreeBounds` for the lists of the reduced weights, from the constants of the explicit
part**: `|K| ≤ Kn/Kd`, `|κ| ≤ kn/kd`, `|f| ≥ fl/fv` (so `|1/f| ≤ fv`), the separations `e/F` of the
roots from `r1`, and the three guards `Kn ≤ Mw·Kd`, `kn ≤ Mw·kd`, `fv·F ≤ Mw·e`
(`ZeroFreeModelCentre.zero_free_bounds_of_apart`). -/
theorem zero_free_bounds_of_lower (K κ f r0 Ru Rt e F Mw Kn Kd kn kd fl fv : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (hKM : Γ ⊢[PRAAx] le Kn (Mw*Kd)) (hκM : Γ ⊢[PRAAx] le kn (Mw*kd))
    (hfM : Γ ⊢[PRAAx] le (fv*F) (Mw*e)) :
    Γ ⊢[PRAAx] zeroFreeBounds K κ Ru (reducedList (qnegative (reciprocal f)) r0 Ru) Rt
      (reducedList (reciprocal f) r0 Rt) Mw :=
  zero_free_bounds_of_apart K κ (reciprocal f) r0 Ru Rt e F fv Mw he hF
    (bounded_radius_mono _ Kn Kd Mw one hKd (le_refl one)
      (le_congr (Common.mul_one_right' _) (.eqRefl _) hKM) hK)
    (bounded_radius_mono _ kn kd Mw one hkd (le_refl one)
      (le_congr (Common.mul_one_right' _) (.eqRefl _) hκM) hκb)
    (bounded_radius_mono_den (le_refl one) hfl (inverse_bound f fl fv hfl hfv lf))
    farU1 farT1 hfM

/-! ### The one-sided bound at a mesh point -/

/-- **The one-sided bound of the untwisted root sum at a mesh point of the real segment, for the
model without partial fractions at `s = 0`**: the last
centre of the headed continuation with the head of the continuation, the scheduled anchor scalar
and the explicit part at the mesh point, for any lower bound `ll/ld` of the anchor value. -/
theorem zero_free_combined_centre_upper_of_lower (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ κa lam0 Rk pk : PTm 1) (ctr : PTm 2) (Jm Sm a0 : PTm 1)
    (x y Ag Ap Am A Ah b R Af AhT : PTm n)
    (f e F Mw J ll ld Kc Kn Kd kn kd fl fv fn fd Nm i gm A0 B0 eb Fb Ak Bk : PTm n)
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
    (hgap : Γ ⊢[PRAAx] le (inst1 a0 y+gm) (inst1 Sm y)) (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] upper
      (fstT (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr (scalarAt T x) x)))
      (fstT (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)))
      (upperNum (headedErrorNum T P x Af AhT) (headedErrorDen T P x)
        ll ld
        (inst1 (headCount g s₀) x*(headCap g s₀ x*Kc)) (nodeDen g x)
        (centreNum (inst1 Ru x) (inst1 Rt x) e F A0 B0 Mw) ((e*A0)*pw J (succ (lastDegree T P x))) fn
        (regularNum Kn Kd kn kd fl fv A0 B0 gm (inst1 Sm y) eb Fb) (regularDen Kd kd fl A0 gm eb))
      (upperDen (headedErrorDen T P x) ll (nodeDen g x)
        ((e*A0)*pw J (succ (lastDegree T P x))) fd (regularDen Kd kd fl A0 gm eb)) :=
  zero_free_headed_centre_upper_free g s₀ c T P K rb κ r0 Ru Wu Rt Wt μ κa ctr
    (scheduleScalar κa lam0 Rk pk)
    (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headNegWeight g s₀ c T P)
    (headArgument g s₀ c T P) (headCount g s₀) x Ag Ap Am A Ah b R Af AhT f e F A0 B0 Mw J ll ld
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
    he hF hA0 hB0 hJ hcan far
    (mesh_real_point Jm Sm a0 Nm i y (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 hS hB0 hctr
      hr0 cut hgap hi).andE₂.andE₁
    bnd hκ hWu hWt farU1 farT1 far1 hfd hfn
    (regular_den_positive Kd kd fl A0 gm eb hKd hkd hfl hA0 hg1 heb)
    (mesh_regular_bounded Jm Sm a0 Nm i y (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0
      (inst1 K x) (inst1 rb x) (inst1 κ x) f Kn Kd kn kd fl fv eb Fb hS hg1 hA0 hB0 hKd hkd hfl hfv
      heb hFb hctr hr0 cut hgap hi lf farb hK hκb)
    (mesh_weight_positive Jm Sm a0 Nm i y (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 f fl
      fv hS hg1 hA0 hB0 hfl hfv hctr hr0 cut hgap hi hfc pf lf)
    (mesh_weight_lower Jm Sm a0 Nm i y (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 f fl fv
      fn fd hS hg1 hA0 hB0 hfl hfv hfn hfd hctr hr0 cut hgap hi lf uf)

#print axioms zero_free_bounds_of_lower
#print axioms zero_free_combined_centre_upper_of_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeSegmentCentre
