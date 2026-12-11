import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrefixPathSide
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeSegmentHeaded

/-!
# The value at the centre and the one-sided bound for the prefix charts

Notation of `UniformCapPrefix`, `PrefixPathSide`: `Gc = prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d`
is the low prefix of the degree `d` of the chart of the long degree `D` of the model without
partial fractions at `s = 0` about `c`; the base germ program is
`prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram`. The value at zero of a low prefix is
the value at zero of the long chart (`UniformCapPrefix.prefix_chart_zero`), so the statements of
`ZeroFreeModelCentre` and of `ZeroFreeSegmentHeaded` hold for the prefix charts with the long
degree in the place of the degree of the continuation in the error of the germ:

* `prefix_program_zero`: `|zeroFreeModel(ctr(t,x)) − G(t,p,x)(0)| ≤ N/(e·e₀·J^(Dl(t,p,x)+1))` for
  the program, `N = centreNum Ru Rt e F e₀ F₀ M`;
* `prefix_centre_model`: `|Gc(0) − (C − k·(Σ_u − Σ_t)(c))| ≤ N/(e·e₀·J^(D+1))`
  (the analogue of `ZeroFreeModelCentre.zero_free_centre_model`);
* `prefix_centre_upper`: the one-sided bound

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + N/(e·e₀·J^(D+1)) + Bc + Bm)·kv/kl`

  for a value `W` with `re W ≥ 0` within `E₁` of `Gc(0)·Ha(0) − (Hp − Hm)·Ha(0)`,
  `Ha = scaled (anchorGerm κa d) lam` (the analogue of `ZeroFreeModelCentre.zero_free_centre_upper`);
* `prefix_headed_centre_upper_free`: the same at the last centre `ctr(T', x)` of the headed
  continuation whose base is `prefixProgram …`, with `D = Dl(T', P', x)` (the analogue of
  `ZeroFreeSegmentHeaded.zero_free_headed_centre_upper_free`).

## Where the lengths of the root lists occur

`centreNum` contains `polarRadius` and `polarCap` (the lengths of the two root lists). In the three
bounds it stands over `e·e₀·J^(D+1)` with `D` the LONG degree: the term `N/(e·e₀·J^(D+1))` is made
small by a lower bound on the long degree, whatever the degree `d` of the continuation. No other
constant of this module contains a list length.

Not proved here: every hypothesis of the four statements. In `prefix_headed_centre_upper_free`:
`path` (`HeadGermStage.headedPathInputs` of the program `prefixProgram`;
`PrefixPathStage.headed_prefix_path` gives it), the starting agreement `overlap`, the caps `capFT`,
`capHT`, the head, the anchor value, the germ at the last centre (`far`, `far0`, `bnd`, `hcan`),
the dictionary (`hκ`, `hWu`, `hWt`, `farU1`, `farT1`, `far1`) and the explicit part.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrefixPathCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (sign positive positiveTerms)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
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
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeStageOne)
open AnchorGermProduct (truncatedProduct)
open AnchorGermTable (anchorGerm)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open PoleSumChart (polarApart)
open PoleSumAnchor (anchorFamily anchor_family_at anchor_scaled_length)
open AgreementEndpointCentre (centrePoint lastWindow lastPrecision)
open HeadGermFactor (headedTable)
open HeadGermStage (headedPathInputs)
open HeadGermCentre (lastDegree half_centre_bound)
open PositivityBoundAbstract (positivity_upper upperNum upperDen)
open PositivityBoundCentre (headed_value_form)
open PositivityBoundHeaded (headedErrorNum headedErrorDen headed_error_den_positive head_value_sign)
open PositivityFreeHeaded (headed_centre_free)
open ZeroFreeModelAlgebra (zeroFreeModel reducedFrom zero_free_split)
open ZeroFreeModelChart (zeroFreeBounds centreNum)
open UniformCapPrefix (prefixChart prefix_chart_length prefix_chart_zero)
open PrefixPathSide (prefixProgram prefix_program_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The value at the centre -/

/-- **The prefix program at zero against the model at the centre of the stage**: the error decays
in the long degree `Dl(t,p,x)`. -/
theorem prefix_program_zero (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (Dl Dg : PTm 3)
    (e F e₀ F₀ M J t p x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical (inst2 ctr t x))
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr t x) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub (inst2 ctr t x) (inst1 r0 x)) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M) :
    Γ ⊢[PRAAx] distanceBounded
      (zeroFreeModel (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctr t x))
      (evaluate (inst3 (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl Dg) t p x) qzero)
      (centreNum (inst1 Ru x) (inst1 Rt x) e F e₀ F₀ M) ((e*e₀)*pw J (succ (inst3 Dl t p x))) := by
  rw [prefix_program_at]
  exact prefix_chart_zero _ _ _ _ _ _ _ _ _ _ _ _ e F e₀ F₀ M J he hF he₀ hF₀ hJ hc far far0 bnd

/-- **The prefix chart at the centre against the split model**:
`|Gc(0) − (C − k·(Σ_u − Σ_t)(c))| ≤ N/(e·e₀·J^(D+1))`, `D` the long degree. -/
theorem prefix_centre_model (K rb κ f r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M J : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) qzero)
      (qsub (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
        (qmul (ReferenceModelAlgebra.factor f (qsub c r0))
          (qsub (rootSum Ru (length Ru) c) (rootSum Rt (length Rt) c))))
      (centreNum Ru Rt e F e₀ F₀ M) ((e*e₀)*pw J (succ D)) :=
  distance_symmetric _ _ _ _
    (positive_product _ _ (positive_product _ _ he he₀)
      (pw_one_le (le_trans Common.one_le_two hJ) _))
    (distance_congr
      (zero_free_split K rb κ f r0 Ru Wu Rt Wt c e F e₀ F₀ he hF he₀ hF₀ hκ hWu hWt far.andE₂.andE₁
        farU1 far.andE₁ farT1 far0 far1)
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (prefix_chart_zero K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M J he hF he₀ hF₀ hJ hc far far0
        bnd))

/-! ### The one-sided bound -/

/-- **The one-sided bound of the untwisted root sum at the centre of a germ of the headed model
whose base is a prefix chart.**
`re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + N/(e·e₀·J^(D+1)) + Bc + Bm)·kv/kl`, `D` the long degree. -/
theorem prefix_centre_upper (W K rb κ f r0 Ru Wu Rt Wt c μ D d κa lam Hp Hm : PTm n)
    (e F e₀ F₀ M J E1n E1d ll ld Bmn Bmd kl kv Bcn Bcd : PTm n)
    -- the continuation
    (window : Γ ⊢[PRAAx] sign (fstT W))
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (qsub
        (qmul (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d)
            (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero)))
        (qmul (qsub Hp Hm)
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero))))
      E1n E1d)
    (hE1 : Γ ⊢[PRAAx] le one E1d)
    -- the head
    (headPos : Γ ⊢[PRAAx] sign (fstT Hp)) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (hBm : Γ ⊢[PRAAx] le one Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamPos : Γ ⊢[PRAAx] positive lam) (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    -- the dictionary
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the explicit part at `s = c − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bcn Bcd)
    (weightPos : Γ ⊢[PRAAx] positive (ReferenceModelAlgebra.factor f (qsub c r0)))
    (weightLower : Γ ⊢[PRAAx] lower (ReferenceModelAlgebra.factor f (qsub c r0)) kl kv) :
    Γ ⊢[PRAAx] upper (fstT (rootSum Ru (length Ru) c)) (fstT (rootSum Rt (length Rt) c))
      (upperNum E1n E1d ll ld Bmn Bmd (centreNum Ru Rt e F e₀ F₀ M) ((e*e₀)*pw J (succ D)) kv Bcn Bcd)
      (upperDen E1d ll Bmd ((e*e₀)*pw J (succ D)) kl Bcd) :=
  positivity_upper W (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) qzero) Hp Hm lam
    (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
    (ReferenceModelAlgebra.factor f (qsub c r0)) (rootSum Ru (length Ru) c)
    (rootSum Rt (length Rt) c) E1n E1d ll ld Bmn Bmd (centreNum Ru Rt e F e₀ F₀ M)
    ((e*e₀)*pw J (succ D)) kl kv Bcn Bcd hE1 hll hld hBm
    (positive_product _ _ (positive_product _ _ he he₀)
      (pw_one_le (le_trans Common.one_le_two hJ) _)) hkl hkv hBc window
    (distance_congr (.eqRefl _) (headed_value_form _ κa d lam Hp Hm) (.eqRefl _) (.eqRefl _) agree)
    lamPos lamLower headPos headNeg
    (prefix_centre_model K rb κ f r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M J he hF he₀ hF₀ hJ hc far far0
      bnd hκ hWu hWt farU1 farT1 far1)
    weightPos weightLower explicitPart

/-! ### The one-sided bound at the last centre of the headed continuation -/

/-- **The one-sided bound of the untwisted root sum at the last centre of the headed continuation
whose base is the family of the prefix charts, without the scalar inequality at the nodes** (the
analogue of `ZeroFreeSegmentHeaded.zero_free_headed_centre_upper_free`). The error of the germ at
the centre is `centreNum/(e·e₀·J^(Dl(T',P',x)+1))`: it decays in the long degree of the last
stage. -/
theorem prefix_headed_centre_upper_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ κa : PTm 1) (ctr : PTm 2) (Dl lam : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1)
    (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (f e F e₀ F₀ Mw J ll ld Aarg Wn Wd kl kv Bcn Bcd : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    -- (ii) the stages and the starting agreement
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram)
      wp ap wm am Nh (anchorFamily κa lam) (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (inst3 (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram) (succ zero)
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
        (inst3 (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram) (scalarAt T x)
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
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hJ : Γ ⊢[PRAAx] le two J)
    (hcan : Γ ⊢[PRAAx] canonical (inst2 ctr (scalarAt T x) x))
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (scalarAt T x) x) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x)) e₀ F₀)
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
    -- the explicit part at `s = c − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular (inst1 K x) (qsub (inst1 rb x) (inst1 r0 x)) (inst1 κ x) f
        (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x))) Bcn Bcd)
    (weightPos : Γ ⊢[PRAAx] positive
      (ReferenceModelAlgebra.factor f (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x))))
    (weightLower : Γ ⊢[PRAAx] lower
      (ReferenceModelAlgebra.factor f (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x))) kl kv) :
    Γ ⊢[PRAAx] upper
      (fstT (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr (scalarAt T x) x)))
      (fstT (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)))
      (upperNum (headedErrorNum T P x Af AhT) (headedErrorDen T P x) ll ld (inst1 Nh x*Wn) Wd
        (centreNum (inst1 Ru x) (inst1 Rt x) e F e₀ F₀ Mw)
        ((e*e₀)*pw J (succ (inst3 Dl (scalarAt T x) (scalarAt P x) x))) kv Bcn Bcd)
      (upperDen (headedErrorDen T P x) ll Wd
        ((e*e₀)*pw J (succ (inst3 Dl (scalarAt T x) (scalarAt P x) x))) kl Bcd) := by
  have hGT : Γ ⊢[PRAAx] length
      (inst3 (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram) (scalarAt T x)
        (scalarAt P x) x) ≐ succ (lastDegree T P x) := by
    rw [prefix_program_at]
    exact prefix_chart_length _ _ _ _ _ _ _ _ _ _ _ _
  have hHT : Γ ⊢[PRAAx] length (inst3 (anchorFamily κa lam) (scalarAt T x) (scalarAt P x) x) ≐
      succ (lastDegree T P x) := by
    rw [anchor_family_at]
    exact anchor_scaled_length _ _ _
  have both := headed_centre_free g s₀ c T P
    (prefixProgram K rb κ r0 Ru Wu Rt Wt μ ctr Dl degreeProgram)
    wp ap wm am Nh (anchorFamily κa lam) x Ag Ap Am A Ah b R Af AhT srcF clock
    hA path overlap hu hv hw final room hT margin hc1 hGT hHT hR capFT capHT
  have ag := both.andE₁
  rw [prefix_program_at, anchor_family_at] at ag
  exact prefix_centre_upper (W := evaluate (lastWindow g s₀ c T P x) centrePoint)
    (K := inst1 K x) (rb := inst1 rb x) (κ := inst1 κ x) (f := f) (r0 := inst1 r0 x)
    (Ru := inst1 Ru x) (Wu := inst1 Wu x) (Rt := inst1 Rt x) (Wt := inst1 Wt x)
    (c := inst2 ctr (scalarAt T x) x) (μ := inst1 μ x)
    (D := inst3 Dl (scalarAt T x) (scalarAt P x) x) (d := lastDegree T P x)
    (κa := inst1 κa x) (lam := inst3 lam (scalarAt T x) (scalarAt P x) x)
    (Hp := evaluate (buffer wp ap (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x))
      centrePoint)
    (Hm := evaluate (buffer wm am (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x))
      centrePoint)
    (e := e) (F := F) (e₀ := e₀) (F₀ := F₀) (M := Mw) (J := J)
    (E1n := headedErrorNum T P x Af AhT)
    (E1d := headedErrorDen T P x) (ll := ll) (ld := ld) (Bmn := inst1 Nh x*Wn) (Bmd := Wd)
    (kl := kl) (kv := kv) (Bcn := Bcn) (Bcd := Bcd)
    (window := both.andE₂) (agree := ag) (hE1 := headed_error_den_positive T P x)
    (headPos := head_value_sign wp ap _ _ _ posW posA)
    (headNeg := half_centre_bound wm am (inst1 Nh x) (lastDegree T P x) (pairT (scalarAt T x) x)
      Aarg Wn Wd hWd rowsW rowsA)
    (hBm := hWd) (hll := hll) (hld := hld) (lamPos := lamPos) (lamLower := lamLower)
    (he := he) (hF := hF) (he₀ := he₀) (hF₀ := hF₀) (hJ := hJ) (hc := hcan) (far := far)
    (far0 := far0) (bnd := bnd) (hκ := hκ) (hWu := hWu) (hWt := hWt) (farU1 := farU1)
    (farT1 := farT1) (far1 := far1) (hkl := hkl) (hkv := hkv) (hBc := hBc)
    (explicitPart := explicitPart) (weightPos := weightPos) (weightLower := weightLower)

#print axioms prefix_program_zero
#print axioms prefix_centre_model
#print axioms prefix_centre_upper
#print axioms prefix_headed_centre_upper_free

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrefixPathCentre
