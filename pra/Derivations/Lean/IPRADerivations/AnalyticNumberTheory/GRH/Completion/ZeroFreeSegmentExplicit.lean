import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeSegmentHeaded

/-!
# The one-sided bound at a mesh point of the real segment, with the explicit part discharged, for the model without partial fractions at `s = 0`

`ZeroFreeSegmentHeaded.zero_free_headed_centre_upper_free` has six hypotheses on the explicit part
of the model at `s = c − r0`, `c = ctr(T(x), x)` the last centre (`explicitPart`, `weightPos`,
`weightLower`, `1 ≤ kl`, `1 ≤ kv`, `1 ≤ Bcd`) and three on the separation of the centre from `r0`
(`far0 : |c − r0| ≥ e₀/F₀`, `1 ≤ e₀`, `1 ≤ F₀`). Here the nine are discharged at a point of the mesh
of the real segment (the analogue of `ExplicitPartHeaded.headed_centre_upper_mesh`):

* `zero_free_headed_centre_upper_mesh`: the last centre is a point of the mesh of the real segment:
  `hctr : ctr(T(x), x) ≐ meshPoint Jm Sm a₀ (i, x)`, `hr0 : r0(x) ≐ chartOrigin Jm(x)`, `i ≤ Nm`,
  `A₀·Sm + B₀·Nm ≤ B₀·a₀`, `a₀ + gm ≤ Sm`. Then `s = c − r0` is real with `|s| ≥ A₀/B₀`
  (`ExplicitPartMesh.mesh_real_point`), which is `far0` with `e₀/F₀ = A₀/B₀`, and

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + N/(e·A₀·J^(d+1)) + Bc + Nh·Wn/Wd)·fn/fd`,
      `N = centreNum Ru Rt e F A₀ B₀ Mw`,
      `Bc = regularNum Mw 1 kn kd fl fv A₀ B₀ gm Sm e F / regularDen 1 kd fl A₀ gm e`
         `= Mw·F/e + fv·B₀·Sm/(fl·A₀·gm) + kn·Sm/(kd·gm)`.

  The bound of `K` is taken from `bnd` (`|K| ≤ Mw`), the separation of the centre from the barrier
  point from `far` (`e/F`). The constants do not depend on the mesh index `i`.

Against `ExplicitPartHeaded.headed_centre_upper_mesh`: no `srcG`, `unitAtNodes`, `scalar`, no
program `M`; the base program is `zeroFreeProgram`; `hq0`, `farU0`, `farT0`, `q0` are absent; `bnd`
is `zeroFreeBounds`; `hWu`, `hWt` are `reducedFrom`; `κ` is a program of the datum. No hypothesis is
added: `far0` is derived.

Not proved here: all the other hypotheses of `zero_free_headed_centre_upper_free`, unchanged
(including `far`, `far1` with the separation `e/F`, and `bnd`), the number `f` (canonical,
nonnegative real, `fl/fv ≤ |f| ≤ fn/fd`), the constant (`|κ(x)| ≤ kn/kd`) and the position of the
mesh.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeSegmentExplicit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianPositiveRealArithmetic (positive positiveTerms)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded qsub qnegative)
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
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeStageOne)
open AnchorGermProduct (truncatedProduct)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open PoleSumChart (polarApart)
open PoleSumAnchor (anchorFamily)
open HeadGermFactor (headedTable)
open HeadGermStage (headedPathInputs)
open HeadGermCentre (lastDegree)
open PositivityBoundAbstract (upperNum upperDen)
open PositivityBoundHeaded (headedErrorNum headedErrorDen)
open ExplicitPartRegular (regularNum regularDen regular_den_positive)
open ExplicitPartMesh (mesh_real_point mesh_regular_bounded mesh_weight_positive mesh_weight_lower)
open RealSegmentMesh (meshPoint)
open WeightedContourRH (chartOrigin)
open ZeroFreeModelAlgebra (reducedFrom)
open ZeroFreeModelChart (zeroFreeBounds centreNum)
open ZeroFreeModelStage (zeroFreeProgram)
open ZeroFreeSegmentHeaded (zero_free_headed_centre_upper_free)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The one-sided bound of the untwisted root sum at a last centre that is a point of the mesh
of the real segment, for the model without partial fractions at `s = 0`, with the explicit part
of the model and the separation of the centre from `r0` discharged.** The last centre is the
mesh point `meshPoint Jm Sm a₀ (i, x)`, the chart point of the real point `(a₀ − i)/Sm` with
`A₀/B₀ ≤ (a₀ − i)/Sm ≤ 1 − g/Sm`; the constants do not depend on `i`. -/
theorem zero_free_headed_centre_upper_mesh (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ κa : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1) (Jm Sm a0 : PTm 1)
    (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (f e F Mw J ll ld Aarg Wn Wd kn kd fl fv fn fd Nm i gm A0 B0 : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    -- (ii) the stages and the starting agreement
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram)
      wp ap wm am Nh (anchorFamily κa lam) (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (inst3 (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ zero)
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
        (inst3 (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) (scalarAt T x)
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
    -- the constant
    (hkd : Γ ⊢[PRAAx] le one kd) (hκb : Γ ⊢[PRAAx] bounded (inst1 κ x) kn kd)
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
        (centreNum (inst1 Ru x) (inst1 Rt x) e F A0 B0 Mw) ((e*A0)*pw J (succ (lastDegree T P x))) fn
        (regularNum Mw one kn kd fl fv A0 B0 gm (inst1 Sm x) e F) (regularDen one kd fl A0 gm e))
      (upperDen (headedErrorDen T P x) ll Wd ((e*A0)*pw J (succ (lastDegree T P x))) fd
        (regularDen one kd fl A0 gm e)) :=
  zero_free_headed_centre_upper_free g s₀ c T P K rb κ r0 Ru Wu Rt Wt μ κa ctr lam wp ap wm am Nh x
    Ag Ap Am A Ah b R Af AhT f e F A0 B0 Mw J ll ld Aarg Wn Wd fd fn
    (regularNum Mw one kn kd fl fv A0 B0 gm (inst1 Sm x) e F) (regularDen one kd fl A0 gm e)
    srcF clock hA path overlap hu hv hw final room hT margin hc1 hR capFT capHT posW posA hWd rowsW
    rowsA hll hld lamPos lamLower he hF hA0 hB0 hJ hcan far
    (mesh_real_point Jm Sm a0 Nm i x (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 hS hB0 hctr
      hr0 cut hgap hi).andE₂.andE₁
    bnd hκ hWu hWt farU1 farT1 far1 hfd hfn
    (regular_den_positive one kd fl A0 gm e (le_refl one) hkd hfl hA0 hg1 he)
    (mesh_regular_bounded Jm Sm a0 Nm i x (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0
      (inst1 K x) (inst1 rb x) (inst1 κ x) f Mw one kn kd fl fv e F hS hg1 hA0 hB0 (le_refl one) hkd
      hfl hfv he hF hctr hr0 cut hgap hi lf far.andE₂.andE₂.andE₁ bnd.andE₂.andE₂.andE₁ hκb)
    (mesh_weight_positive Jm Sm a0 Nm i x (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 f fl
      fv hS hg1 hA0 hB0 hfl hfv hctr hr0 cut hgap hi hfc pf lf)
    (mesh_weight_lower Jm Sm a0 Nm i x (inst2 ctr (scalarAt T x) x) (inst1 r0 x) gm A0 B0 f fl fv
      fn fd hS hg1 hA0 hB0 hfl hfv hfn hfd hctr hr0 cut hgap hi lf uf)

#print axioms zero_free_headed_centre_upper_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeSegmentExplicit
