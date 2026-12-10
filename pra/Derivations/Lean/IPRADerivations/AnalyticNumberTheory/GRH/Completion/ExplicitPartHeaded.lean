import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundHeaded
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartMesh

/-!
# The one-sided bound at a real last centre, with the explicit part discharged

`PositivityBoundHeaded.headed_centre_upper` has six hypotheses on the explicit part of the model
at `s = c − r0`, `c = ctr(T(x), x)` the last centre: `explicitPart`, `weightPos`, `weightLower`,
`1 ≤ kl`, `1 ≤ kv`, `1 ≤ Bcd`. Here they are discharged by `ExplicitPartCentre` from hypotheses
that `headed_centre_upper` has already (`far`, `far1`, `bnd`, `1 ≤ e`, `1 ≤ F`) and from

* the number `f`: canonical, nonnegative real, `fl/fv ≤ |f| ≤ fn/fd` (for the two forms of the
  number of characters: `ExplicitPartFactor.standard_natural_*`, `scaled_natural_*`);
* the constant: `|κ| ≤ kn/kd` (`KappaLinkBound.kappa_bound`: `kn = kappaCap q d J`, `kd = 1`);
* the centre is real and strictly between the poles `0` and `1` of the factor: `c − r0` and
  `1 − (c − r0)` are nonnegative reals (at the points of the mesh of the real segment:
  `ExplicitPartMesh.mesh_real_point`).

The bound of `K` is taken from `bnd` (`|K| ≤ Mw`), the three separations from `far`, `far1`
(`e/F`).

* `headed_centre_upper_real`: the conclusion of `headed_centre_upper` with

      `kl/kv = fd/fn`,
      `Bcn/Bcd = explicitNum/explicitDen = (Mw + kn/kd)·(F/e) + (fv/fl)·(F/e)²`,
      `explicitNum = F·((Mw·kd + kn·1)·fl·e + fv·(1·kd)·F)`,   `explicitDen = 1·kd·fl·(e·e)`.

* `headed_centre_upper_mesh`: the last centre is a point of the mesh of the real segment:
  `hctr : ctr(T(x), x) ≐ meshPoint Jm Sm a₀ (i, x)`, `hr0 : r0(x) ≐ chartOrigin Jm(x)`, `i ≤ Nm`,
  `A₀·Sm + B₀·Nm ≤ B₀·a₀`, `a₀ + gm ≤ Sm`. That the centre is real is then derived
  (`ExplicitPartMesh.mesh_real_point`), and the separations of `s` from `0` and `1` are those of
  the mesh, `A₀/B₀` and `gm/Sm`, so that the root separation `e/F` enters the regular part only
  through the term of `β`:

      `kl/kv = fd/fn`,
      `Bcn/Bcd = regularNum Mw 1 kn kd fl fv A₀ B₀ gm Sm e F / regularDen 1 kd fl A₀ gm e`
               `= Mw·F/e + fv·B₀·Sm/(fl·A₀·gm) + kn·Sm/(kd·gm)`.

  The constants do not depend on the mesh index `i`.

Not proved here: all the other hypotheses of `headed_centre_upper`, unchanged (including `far`,
`far1` with the separation `e/F`), and the groups of hypotheses listed above.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartHeaded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRealArithmetic (sign positive positiveTerms)
open GaussianRationalHorner (evaluate qmul qzero canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianUniformFiniteSumBound (summandsBounded)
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
open FinitePolePilotChain (diskCap)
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
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polar_chart_length)
open PoleSumStage (polarProgram polar_program_at)
open PoleSumAnchor (anchorFamily anchor_family_at anchor_scaled_length)
open AgreementEndpointCentre (centrePoint centre_positive window_positive lastWindow lastPrecision)
open HeadGermFactor (headedTable)
open HeadGermStage (headedPathInputs)
open HeadGermNodes (headPosWeight headNegWeight headArgument headCount head_positive)
open HeadGermCentre (lastDegree half_centre_bound headed_centre)
open PositivityBoundAbstract (upperNum upperDen)
open PositivityBoundHeaded (headedErrorNum headedErrorDen headed_centre_upper)
open ExplicitPartCentre (centre_regular_far centre_weight_positive centre_weight_lower
  polar_bound_K)
open ExplicitPartRegular (regularNum regularDen regular_den_positive)
open ExplicitPartMesh (mesh_regular_bounded mesh_weight_positive mesh_weight_lower)
open RealSegmentMesh (meshPoint)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of the bound `(Mw + kn/kd)·(F/e) + (fv/fl)·(F/e)²` of the regular part. -/
abbrev explicitNum (Mw kn kd fl fv e F : PTm n) : PTm n :=
  F*((Mw*kd+kn*one)*fl*e+fv*(one*kd)*F)

/-- The denominator `kd·fl·e²` of the bound of the regular part. -/
abbrev explicitDen (kd fl e : PTm n) : PTm n := one*kd*fl*(e*e)

theorem explicit_den_positive (kd fl e : PTm n) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le one (explicitDen kd fl e) :=
  positive_product _ _ (positive_product _ _ (positive_product _ _ (le_refl one) hkd) hfl)
    (positive_product _ _ he he)

/-- **The one-sided bound of the untwisted root sum at a real last centre, with the explicit part
of the model discharged.** -/
theorem headed_centre_upper_real (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1)
    (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Aarg Wn Wd kn kd fl fv fn fd : PTm n)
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
      wp ap wm am Nh (anchorFamily κa lam) (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ zero)
            (nodeStageOne g c T P x) x)
          (buffer wp ap (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (buffer wm am (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 (anchorFamily κa lam) (succ zero) (nodeStageOne g c T P x) x)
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
        (buffer wp ap (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x))
        (buffer wm am (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x)) (lastDegree T P x))
      R one Af one)
    (capHT : Γ ⊢[PRAAx] diskCap (inst3 (anchorFamily κa lam) (scalarAt T x) (scalarAt P x) x)
      R one AhT one)
    -- the head at the last stage
    (posW : Γ ⊢[PRAAx] positiveTerms wp (inst1 Nh x) (pairT (scalarAt T x) x))
    (posA : Γ ⊢[PRAAx] positiveTerms ap (inst1 Nh x) (pairT (scalarAt T x) x))
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (rowsW : Γ ⊢[PRAAx] summandsBounded wm (inst1 Nh x) (pairT (scalarAt T x) x) Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded am (inst1 Nh x) (pairT (scalarAt T x) x) Aarg one)
    -- the anchor value at the last stage
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamPos : Γ ⊢[PRAAx] positive (inst3 lam (scalarAt T x) (scalarAt P x) x))
    (lamLower : Γ ⊢[PRAAx] lower (inst3 lam (scalarAt T x) (scalarAt P x) x) ll ld)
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
    -- the constant
    (hkd : Γ ⊢[PRAAx] le one kd) (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
    -- the centre is real, strictly between `0` and `1`
    (px : Γ ⊢[PRAAx] positive (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x)))
    (p1 : Γ ⊢[PRAAx] positive
      (qsub GaussianRationalReciprocal.qone (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x)))) :
    Γ ⊢[PRAAx] upper
      (fstT (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr (scalarAt T x) x)))
      (fstT (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)))
      (upperNum (headedErrorNum T P x Af AhT) (headedErrorDen T P x) ll ld (inst1 Nh x*Wn) Wd
        (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw) (e*pw J (succ (lastDegree T P x))) fn
        (explicitNum Mw kn kd fl fv e F) (explicitDen kd fl e))
      (upperDen (headedErrorDen T P x) ll Wd (e*pw J (succ (lastDegree T P x))) fd
        (explicitDen kd fl e)) :=
  headed_centre_upper g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa ctr lam wp ap wm am Nh x Ag Ap Am A
    Ah b R Af AhT κ f e F Mw J ll ld Aarg Wn Wd fd fn (explicitNum Mw kn kd fl fv e F)
    (explicitDen kd fl e) srcF srcG clock unitAtNodes scalar hA path overlap hu hv hw final room hT
    margin hc1 hR capFT capHT posW posA hWd rowsW rowsA hll hld lamPos lamLower he hF hJ hcan far
    bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hfd hfn (explicit_den_positive kd fl e hkd hfl he)
    (centre_regular_far (inst1 K x) (inst1 rb x) κ f (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (scalarAt T x) x) Mw one kn kd fl fv e F (le_refl one) hkd hfl hfv he hF lf far
      far1 (polar_bound_K _ _ _ _ _ _ _ bnd) hκb)
    (centre_weight_positive f (inst1 r0 x) (inst2 ctr (scalarAt T x) x) fl fv e F e F hfl hfv he hF
      he hF hfc pf lf px far.andE₂.andE₂.andE₂ p1 far1)
    (centre_weight_lower f (inst1 r0 x) (inst2 ctr (scalarAt T x) x) fl fv e F e F fn fd hfl hfv he
      hF he hF hfn hfd lf uf px far.andE₂.andE₂.andE₂ p1 far1)

/-- **The one-sided bound of the untwisted root sum at a last centre that is a point of the mesh
of the real segment, with the explicit part of the model discharged.** The last centre is the
mesh point `meshPoint Jm Sm a₀ (i, x)`, the chart point of the real point `(a₀ − i)/Sm` with
`A₀/B₀ ≤ (a₀ − i)/Sm ≤ 1 − g/Sm`; the constants do not depend on `i`. -/
theorem headed_centre_upper_mesh (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1) (Jm Sm a0 : PTm 1)
    (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Aarg Wn Wd kn kd fl fv fn fd Nm i gm A0 B0 : PTm n)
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
      wp ap wm am Nh (anchorFamily κa lam) (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ zero)
            (nodeStageOne g c T P x) x)
          (buffer wp ap (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (buffer wm am (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 (anchorFamily κa lam) (succ zero) (nodeStageOne g c T P x) x)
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
        (buffer wp ap (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x))
        (buffer wm am (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x)) (lastDegree T P x))
      R one Af one)
    (capHT : Γ ⊢[PRAAx] diskCap (inst3 (anchorFamily κa lam) (scalarAt T x) (scalarAt P x) x)
      R one AhT one)
    -- the head at the last stage
    (posW : Γ ⊢[PRAAx] positiveTerms wp (inst1 Nh x) (pairT (scalarAt T x) x))
    (posA : Γ ⊢[PRAAx] positiveTerms ap (inst1 Nh x) (pairT (scalarAt T x) x))
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (rowsW : Γ ⊢[PRAAx] summandsBounded wm (inst1 Nh x) (pairT (scalarAt T x) x) Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded am (inst1 Nh x) (pairT (scalarAt T x) x) Aarg one)
    -- the anchor value at the last stage
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamPos : Γ ⊢[PRAAx] positive (inst3 lam (scalarAt T x) (scalarAt P x) x))
    (lamLower : Γ ⊢[PRAAx] lower (inst3 lam (scalarAt T x) (scalarAt P x) x) ll ld)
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
    -- the constant
    (hkd : Γ ⊢[PRAAx] le one kd) (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
    -- the last centre is a point of the mesh of the real segment
    (hS : Γ ⊢[PRAAx] le one (inst1 Sm x)) (hg1 : Γ ⊢[PRAAx] le one gm)
    (hA0 : Γ ⊢[PRAAx] le one A0) (hB0 : Γ ⊢[PRAAx] le one B0)
    (hctr : Γ ⊢[PRAAx] inst2 ctr (scalarAt T x) x ≐ inst2 (meshPoint Jm Sm a0) i x)
    (hr0 : Γ ⊢[PRAAx] inst1 r0 x ≐ chartOrigin (inst1 Jm x))
    (cut : Γ ⊢[PRAAx] le (A0*inst1 Sm x+B0*Nm) (B0*inst1 a0 x))
    (hgap : Γ ⊢[PRAAx] le (inst1 a0 x+gm) (inst1 Sm x)) (hi : Γ ⊢[PRAAx] le i Nm) :
    Γ ⊢[PRAAx] upper
      (fstT (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr (scalarAt T x) x)))
      (fstT (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)))
      (upperNum (headedErrorNum T P x Af AhT) (headedErrorDen T P x) ll ld (inst1 Nh x*Wn) Wd
        (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw) (e*pw J (succ (lastDegree T P x))) fn
        (regularNum Mw one kn kd fl fv A0 B0 gm (inst1 Sm x) e F) (regularDen one kd fl A0 gm e))
      (upperDen (headedErrorDen T P x) ll Wd (e*pw J (succ (lastDegree T P x))) fd
        (regularDen one kd fl A0 gm e)) :=
  headed_centre_upper g s₀ M c T P K rb q0 r0 Ru Wu Rt Wt μ κa ctr lam wp ap wm am Nh x Ag Ap Am A
    Ah b R Af AhT κ f e F Mw J ll ld Aarg Wn Wd fd fn
    (regularNum Mw one kn kd fl fv A0 B0 gm (inst1 Sm x) e F) (regularDen one kd fl A0 gm e)
    srcF srcG clock unitAtNodes scalar hA path overlap hu hv hw final room hT
    margin hc1 hR capFT capHT posW posA hWd rowsW rowsA hll hld lamPos lamLower he hF hJ hcan far
    bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hfd hfn
    (regular_den_positive one kd fl A0 gm e (le_refl one) hkd hfl hA0 hg1 he)
    (mesh_regular_bounded Jm Sm a0 Nm i x (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0
      (inst1 K x) (inst1 rb x) κ f Mw one kn kd fl fv e F hS hg1 hA0 hB0 (le_refl one) hkd hfl hfv
      he hF hctr hr0 cut hgap hi lf far.andE₂.andE₂.andE₁ (polar_bound_K _ _ _ _ _ _ _ bnd) hκb)
    (mesh_weight_positive Jm Sm a0 Nm i x (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 f fl
      fv hS hg1 hA0 hB0 hfl hfv hctr hr0 cut hgap hi hfc pf lf)
    (mesh_weight_lower Jm Sm a0 Nm i x (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 f fl fv
      fn fd hS hg1 hA0 hB0 hfl hfv hfn hfd hctr hr0 cut hgap hi lf uf)

#print axioms headed_centre_upper_real
#print axioms headed_centre_upper_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartHeaded
