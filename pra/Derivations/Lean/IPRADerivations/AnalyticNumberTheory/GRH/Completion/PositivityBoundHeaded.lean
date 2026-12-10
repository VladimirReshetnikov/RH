import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermNodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundCentre

/-!
# The one-sided bound of the untwisted root sum at the last centre of the headed continuation

Notation of `HeadGermCentre`: `T' = T(x)`, `P' = P(x)`, `d = lastDegree T P x`,
`p = lastPrecision T P x`, `W_T` the window polynomial of the last stage. The headed model program
is taken with

* the base germ program `G = PoleSumStage.polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram`
  (the charts of the pole sum; the last centre is `c = ctr(T', x)`), and
* the factor family `H = PoleSumAnchor.anchorFamily κa lam` (`lam(t,p,x)·anchorGerm κa(x) d`).

Then `HeadGermCentre.headed_centre` gives `re W_T(0) ≥ 0` and
`|W_T(0) − (G_T(0)·H_T(0) − (Hp_T(0) − Hm_T(0))·H_T(0))| ≤ E₁`,
`E₁ = 2^-p + d·Af·AhT/2^(d+1)` (`headedErrorNum/headedErrorDen`), and
`PositivityBoundCentre.centre_upper` applies:

* `head_value_sign`: `re Hp_T(0) ≥ 0` for a half with nonnegative real weights and arguments
  (`AgreementEndpointCentre.window_positive` at the centre);
* `cont_head_positive`: the weights and arguments of the positive half of the head of the
  continuation (`HeadGermNodes.headPosWeight`, `headArgument`) are nonnegative reals
  (`HeadGermNodes.head_positive`): the hypotheses `posW`, `posA` below for that head;
* `headed_centre_upper`: **at the last centre `c = ctr(T', x)` of the stage path**

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + A/(e·J^(d+1)) + Bc + Nh·Wn/Wd)·kv/kl`,

  `Σ_u`, `Σ_t` the root sums of `Ru(x)`, `Rt(x)`, `A = polarRadius`, `Nh·Wn/Wd` the bound of the
  negative half of the head (`HeadGermCentre.half_centre_bound`).

Hypotheses of `headed_centre_upper` (none proved here):
* those of `HeadGermCentre.headed_centre` for this `G`, `H`: (i) `srcF`, `srcG`, `clock`,
  `unitAtNodes`, `scalar`; (ii) `hA`, `path`, `overlap`; (v) `hu`, `hv`, `hw`, `final`, `room`,
  `hT`, `margin`, `hc1`; the caps `hR`, `capFT`, `capHT` of the two factors at the last stage (the
  two lengths are discharged);
* the head: `posW`, `posA` (nonnegative weights and arguments of the positive half on the node
  range at `(T', x)`), `rowsW`, `rowsA` (`|wm_i| ≤ Wn/Wd`, `|am_i| ≤ Aarg` for the negative half),
  `1 ≤ Wd`;
* the anchor value `lam(T', P', x)`: nonnegative real, `≥ ll/ld`, `1 ≤ ll`, `1 ≤ ld`;
* the germ at the last centre: `1 ≤ e`, `1 ≤ F`, `2 ≤ J`, `c` canonical, `far`, `bnd`;
* the model dictionary: `hq0`, `hκ`, `hWu`, `hWt`, `farU0`, `farU1`, `farT0`, `farT1`, `far1`;
* the explicit part at `s = c − r0`: `explicitPart`, `weightPos`, `weightLower`, `1 ≤ kl`,
  `1 ≤ kv`, `1 ≤ Bcd`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundHeaded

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
open PositivityBoundCentre (centre_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of the error `2^-p + d·Af·AhT/2^(d+1)` of `HeadGermCentre.headed_centre`. -/
abbrev headedErrorNum (T P : PTm 1) (x Af AhT : PTm n) : PTm n :=
  one*((one*one)*unit (succ (lastDegree T P x)))+
    monus (lastDegree T P x+lastDegree T P x) (lastDegree T P x)*(Af*AhT)*unit (lastPrecision T P x)

/-- The denominator `2^p·2^(d+1)` of the error of `HeadGermCentre.headed_centre`. -/
abbrev headedErrorDen (T P : PTm 1) (x : PTm n) : PTm n :=
  unit (lastPrecision T P x)*((one*one)*unit (succ (lastDegree T P x)))

theorem headed_error_den_positive (T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le one (headedErrorDen T P x) :=
  positive_product _ _ (unit_positive _)
    (positive_product _ _ (positive_product _ _ (le_refl one) (le_refl one)) (unit_positive _))

/-- **The value at the centre of a half with nonnegative weights and arguments has nonnegative
real part.** -/
theorem head_value_sign (weight argument : PTm 2) (d N y : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y) :
    Γ ⊢[PRAAx] sign (fstT (evaluate (buffer weight argument d N y) centrePoint)) :=
  (window_positive weight argument d N y centrePoint centre_positive hw ha).andE₂

/-- **The positive half of the head of the continuation has nonnegative weights and arguments** on
its node range at every stage datum. -/
theorem cont_head_positive (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] positiveTerms (headPosWeight g s₀ c T P) (inst1 (headCount g s₀) x) (pairT t x) ⋏
      positiveTerms (headArgument g s₀ c T P) (inst1 (headCount g s₀) x) (pairT t x) :=
  have h := head_positive g s₀ c T P (inst1 (headCount g s₀) x) t x srcF clock hv
  .andI h.andE₁ h.andE₂.andE₂

/-- **The one-sided bound of the untwisted root sum at the last centre of the headed
continuation.** -/
theorem headed_centre_upper (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1)
    (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Aarg Wn Wd kl kv Bcn Bcd : PTm n)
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
    -- the explicit part at `s = c − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular (inst1 K x) (qsub (inst1 rb x) (inst1 r0 x)) κ f
        (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x))) Bcn Bcd)
    (weightPos : Γ ⊢[PRAAx] positive
      (ReferenceModelAlgebra.factor f (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x))))
    (weightLower : Γ ⊢[PRAAx] lower
      (ReferenceModelAlgebra.factor f (qsub (inst2 ctr (scalarAt T x) x) (inst1 r0 x))) kl kv) :
    Γ ⊢[PRAAx] upper
      (fstT (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst2 ctr (scalarAt T x) x)))
      (fstT (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 ctr (scalarAt T x) x)))
      (upperNum (headedErrorNum T P x Af AhT) (headedErrorDen T P x) ll ld (inst1 Nh x*Wn) Wd
        (polarRadius (inst1 Ru x) (inst1 Rt x) F Mw) (e*pw J (succ (lastDegree T P x))) kv Bcn Bcd)
      (upperDen (headedErrorDen T P x) ll Wd (e*pw J (succ (lastDegree T P x))) kl Bcd) := by
  have hGT : Γ ⊢[PRAAx] length
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (scalarAt T x)
        (scalarAt P x) x) ≐ succ (lastDegree T P x) := by
    rw [polar_program_at]
    exact polar_chart_length _ _ _ _ _ _ _ _ _ _ _
  have hHT : Γ ⊢[PRAAx] length (inst3 (anchorFamily κa lam) (scalarAt T x) (scalarAt P x) x) ≐
      succ (lastDegree T P x) := by
    rw [anchor_family_at]
    exact anchor_scaled_length _ _ _
  have both := headed_centre g s₀ M c T P (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram)
    wp ap wm am Nh (anchorFamily κa lam) x Ag Ap Am A Ah b R Af AhT srcF srcG clock unitAtNodes
    scalar hA path overlap hu hv hw final room hT margin hc1 hGT hHT hR capFT capHT
  have ag := both.andE₁
  rw [polar_program_at, anchor_family_at] at ag
  exact centre_upper (W := evaluate (lastWindow g s₀ c T P x) centrePoint)
    (K := inst1 K x) (rb := inst1 rb x) (q0 := inst1 q0 x) (κ := κ) (f := f) (r0 := inst1 r0 x)
    (Ru := inst1 Ru x) (Wu := inst1 Wu x) (Rt := inst1 Rt x) (Wt := inst1 Wt x)
    (c := inst2 ctr (scalarAt T x) x) (μ := inst1 μ x) (d := lastDegree T P x)
    (κa := inst1 κa x) (lam := inst3 lam (scalarAt T x) (scalarAt P x) x)
    (Hp := evaluate (buffer wp ap (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x))
      centrePoint)
    (Hm := evaluate (buffer wm am (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x))
      centrePoint)
    (e := e) (F := F) (Mw := Mw) (J := J) (E1n := headedErrorNum T P x Af AhT)
    (E1d := headedErrorDen T P x) (ll := ll) (ld := ld) (Bmn := inst1 Nh x*Wn) (Bmd := Wd)
    (kl := kl) (kv := kv) (Bcn := Bcn) (Bcd := Bcd)
    (window := both.andE₂) (agree := ag) (hE1 := headed_error_den_positive T P x)
    (headPos := head_value_sign wp ap _ _ _ posW posA)
    (headNeg := half_centre_bound wm am (inst1 Nh x) (lastDegree T P x) (pairT (scalarAt T x) x)
      Aarg Wn Wd hWd rowsW rowsA)
    (hBm := hWd) (hll := hll) (hld := hld) (lamPos := lamPos) (lamLower := lamLower)
    (he := he) (hF := hF) (hJ := hJ) (hc := hcan) (far := far) (bnd := bnd) (hq0 := hq0)
    (hκ := hκ) (hWu := hWu) (hWt := hWt) (farU0 := farU0) (farU1 := farU1) (farT0 := farT0)
    (farT1 := farT1) (far1 := far1) (hkl := hkl) (hkv := hkv) (hBc := hBc)
    (explicitPart := explicitPart) (weightPos := weightPos) (weightLower := weightLower)

#print axioms head_value_sign
#print axioms cont_head_positive
#print axioms headed_centre_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundHeaded
