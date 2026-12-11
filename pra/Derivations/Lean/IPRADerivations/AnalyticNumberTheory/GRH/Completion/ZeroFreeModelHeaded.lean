import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundHeaded
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelCentre

/-!
# The one-sided bound at the last centre of the headed continuation, for the model without partial fractions at `s = 0`

Notation of `PositivityBoundHeaded`: `T' = T(x)`, `P' = P(x)`, `d = lastDegree T P x`,
`p = lastPrecision T P x`, `W_T` the window polynomial of the last stage. The headed model program is
taken with

* the base germ program `G = ZeroFreeModelStage.zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram`
  (the charts of `K/(z − rb) + κ/(z − r0) + (1/(z − r0))·(Σ_t + Σ_u)` with the reduced weights; the
  last centre is `c = ctr(T', x)`), and
* the factor family `H = PoleSumAnchor.anchorFamily κa lam`.

`HeadGermCentre.headed_centre` (stated for an arbitrary base program) gives `re W_T(0) ≥ 0` and the
agreement at the centre, and `ZeroFreeModelCentre.zero_free_centre_upper` applies:

* `zero_free_headed_centre_upper`: **at the last centre `c = ctr(T', x)` of the stage path**

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + N/(e·e₀·J^(d+1)) + Bc + Nh·Wn/Wd)·kv/kl`,

  `N = centreNum Ru Rt e F e₀ F₀ Mw`, the other terms as in
  `PositivityBoundHeaded.headed_centre_upper`.

Against `PositivityBoundHeaded.headed_centre_upper`: the hypotheses `hq0`, `farU0`, `farT0` are
absent; `bnd` is `zeroFreeBounds` (`|K|, |κ| ≤ Mw` and the reduced weights); `hWu`, `hWt` are
`reducedFrom`; `κ` is a program of the datum (it is a scalar of the model program); `far0`
(`|c − r0| ≥ e₀/F₀`) is added; `path`, `overlap`, `capFT` are stated for the program
`zeroFreeProgram`.

Hypotheses (none proved here): those of `HeadGermCentre.headed_centre` for this `G`, `H` ((i), (ii),
(v), the caps `hR`, `capFT`, `capHT`); the head (`posW`, `posA`, `rowsW`, `rowsA`, `1 ≤ Wd`); the
anchor value; the germ at the last centre (`1 ≤ e, F, e₀, F₀`, `2 ≤ J`, `c` canonical, `far`, `far0`,
`bnd`); the dictionary (`hκ`, `hWu`, `hWt`, `farU1`, `farT1`, `far1`); the explicit part.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelHeaded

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
open PoleSumAnchor (anchorFamily anchor_family_at anchor_scaled_length)
open AgreementEndpointCentre (centrePoint centre_positive window_positive lastWindow lastPrecision)
open HeadGermFactor (headedTable)
open HeadGermStage (headedPathInputs)
open HeadGermNodes (headPosWeight headNegWeight headArgument headCount head_positive)
open HeadGermCentre (lastDegree half_centre_bound headed_centre)
open PoleSumChart (polarApart)
open PositivityBoundAbstract (upperNum upperDen)
open PositivityBoundHeaded (headedErrorNum headedErrorDen headed_error_den_positive head_value_sign)
open ZeroFreeModelAlgebra (reducedFrom)
open ZeroFreeModelChart (zeroFreeBounds centreNum zero_free_chart_length)
open ZeroFreeModelStage (zeroFreeProgram zero_free_program_at)
open ZeroFreeModelCentre (zero_free_centre_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The one-sided bound of the untwisted root sum at the last centre of the headed
continuation, for the model without partial fractions at `s = 0`.** -/
theorem zero_free_headed_centre_upper (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ κa : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1)
    (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (f e F e₀ F₀ Mw J ll ld Aarg Wn Wd kl kv Bcn Bcd : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀)
      (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M) (nodeWindow g s₀ c T P x) x)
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
        (centreNum (inst1 Ru x) (inst1 Rt x) e F e₀ F₀ Mw) ((e*e₀)*pw J (succ (lastDegree T P x)))
        kv Bcn Bcd)
      (upperDen (headedErrorDen T P x) ll Wd ((e*e₀)*pw J (succ (lastDegree T P x))) kl Bcd) := by
  have hGT : Γ ⊢[PRAAx] length
      (inst3 (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) (scalarAt T x)
        (scalarAt P x) x) ≐ succ (lastDegree T P x) := by
    rw [zero_free_program_at]
    exact zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _
  have hHT : Γ ⊢[PRAAx] length (inst3 (anchorFamily κa lam) (scalarAt T x) (scalarAt P x) x) ≐
      succ (lastDegree T P x) := by
    rw [anchor_family_at]
    exact anchor_scaled_length _ _ _
  have both := headed_centre g s₀ M c T P (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram)
    wp ap wm am Nh (anchorFamily κa lam) x Ag Ap Am A Ah b R Af AhT srcF srcG clock unitAtNodes
    scalar hA path overlap hu hv hw final room hT margin hc1 hGT hHT hR capFT capHT
  have ag := both.andE₁
  rw [zero_free_program_at, anchor_family_at] at ag
  exact zero_free_centre_upper (W := evaluate (lastWindow g s₀ c T P x) centrePoint)
    (K := inst1 K x) (rb := inst1 rb x) (κ := inst1 κ x) (f := f) (r0 := inst1 r0 x)
    (Ru := inst1 Ru x) (Wu := inst1 Wu x) (Rt := inst1 Rt x) (Wt := inst1 Wt x)
    (c := inst2 ctr (scalarAt T x) x) (μ := inst1 μ x) (d := lastDegree T P x)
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

#print axioms zero_free_headed_centre_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelHeaded
