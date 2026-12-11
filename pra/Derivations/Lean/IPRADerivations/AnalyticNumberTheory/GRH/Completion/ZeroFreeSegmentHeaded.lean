import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityFreeHeaded
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelCentre

/-!
# The headed continuation for the model without partial fractions at `s = 0`, without the scalar inequality at the nodes

Notation of `ZeroFreeModelStage` and `ZeroFreeModelHeaded`: the base germ program is

  `G = ZeroFreeModelStage.zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram`

(the charts of `K/(z − rb) + κ/(z − r0) + (1/(z − r0))·(Σ_t + Σ_u)` with the reduced weights
`±(1/f)/(r1 − p)`), the factor family is `H = PoleSumAnchor.anchorFamily κa lam`.

`ZeroFreeModelStage.headed_zero_free_agreement` and
`ZeroFreeModelHeaded.zero_free_headed_centre_upper` take the node-wise guards `unitAtNodes`, `scalar`
(the scalar inequality `scalarAtCutoff11` at every node of the window `nodeWindow g s₀ c T P x`), the
second source guard `srcG` and the program `M` of the two guards, and only pass them down to
`HeadGermAgreement.headed_agreement`, resp. `HeadGermCentre.headed_centre`. `PositivityFreeHeaded`
restates these two for an arbitrary base program without the three guards. Here the two theorems
of the zero-free model are restated on `PositivityFreeHeaded`:

* `headed_zero_free_agreement_free`: `ZeroFreeModelStage.headed_zero_free_agreement` without
  `srcG`, `unitAtNodes`, `scalar`, `Ms` (`PositivityFreeHeaded.headed_agreement_free` and
  `ZeroFreeModelStage.headed_zero_free_path`);
* `zero_free_headed_centre_upper_free`: `ZeroFreeModelHeaded.zero_free_headed_centre_upper` without
  `srcG`, `unitAtNodes`, `scalar`, `M` (`PositivityFreeHeaded.headed_centre_free` and
  `ZeroFreeModelCentre.zero_free_centre_upper`): **at the last centre `c = ctr(T', x)`**

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + N/(e·e₀·J^(d+1)) + Bc + Nh·Wn/Wd)·kv/kl`,

  `N = centreNum Ru Rt e F e₀ F₀ Mw`.

Every other hypothesis and both conclusions are copied unchanged; the proofs are those of the
originals with the two lemmas of `PositivityFreeHeaded` in place of those of `HeadGermAgreement`,
`HeadGermCentre`.

Against `PositivityFreeHeaded.headed_centre_upper_free` (the model with partial fractions at
`s = 0`): `hq0`, `farU0`, `farT0`, the program `q0` and `polarBounds` are absent; `bnd` is
`zeroFreeBounds`; `hWu`, `hWt` are `reducedFrom`; `κ` is a program of the datum; `far0`
(`|c − r0| ≥ e₀/F₀`) is added.

Not proved here: every hypothesis of the two theorems. In particular `path` (in
`zero_free_headed_centre_upper_free`: `headedPathInputs` of the program `zeroFreeProgram`;
`ZeroFreeModelStage.headed_zero_free_path` gives it from the separations and numeric relations of
`headedZeroFreePathInputs`), the starting agreement `overlap`, the caps `capFT`, `capHT`, the head,
the anchor value, the germ at the last centre (`far`, `far0`, `bnd`), the dictionary (`hκ`, `hWu`,
`hWt`, `farU1`, `farT1`, `far1`) and the explicit part.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeSegmentHeaded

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
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeStageOne)
open AnchorGermProduct (truncatedProduct)
open ModelJoinProduct (productProgram)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open PoleSumChart (polarApart)
open PoleSumStage (pathSteps)
open PoleSumAnchor (anchorFamily anchor_family_at anchor_scaled_length)
open AgreementEndpointCentre (centrePoint lastWindow lastPrecision)
open HeadGermFactor (headedTable)
open HeadGermStage (headHalf headedFactor headedPathInputs)
open HeadGermCentre (lastDegree half_centre_bound)
open PositivityBoundAbstract (upperNum upperDen)
open PositivityBoundHeaded (headedErrorNum headedErrorDen headed_error_den_positive head_value_sign)
open PositivityFreeHeaded (headed_agreement_free headed_centre_free)
open ZeroFreeModelAlgebra (reducedFrom)
open ZeroFreeModelChart (zeroFreeBounds zeroFreeChart centreNum zero_free_chart_length)
open ZeroFreeModelStage (zeroFreeProgram zero_free_program_at headedZeroFreePathInputs
  headed_zero_free_path)
open ZeroFreeModelCentre (zero_free_centre_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The agreement -/

/-- **The agreement at the last stage for the headed model whose base is the model without partial
fractions at `s = 0`**: the window polynomial of the stage `T(x)` agrees, on the inner disk and
within `2^-(P(x) ∸ (d+1))`, with the truncated product of
`(chart of the zero-free model at the last centre) − Hp + Hm` and the factor germ
(`PositivityFreeHeaded.headed_agreement_free` with `G = zeroFreeProgram …`:
`ZeroFreeModelStage.headed_zero_free_agreement` without `srcG`, `unitAtNodes`, `scalar`). -/
theorem headed_zero_free_agreement_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3)
    (x e F e₀ F₀ M U V J A0 AR Ag kb Ap Am A Ah b : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    -- (ii) the model
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hV : Γ ⊢[PRAAx] le one V) (hM : Γ ⊢[PRAAx] le one M) (hJ : Γ ⊢[PRAAx] le two J)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*num 128*(two*F₀)) (e₀*(V*one)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (reachJ₀ : Γ ⊢[PRAAx] le (U*(J*F₀)) (e₀*(V*num 8)))
    (hA0 : Γ ⊢[PRAAx] le (one*(num 3*F₀)) A0)
    (hAg : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F₀))+two*(A0*AR)) Ag)
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    -- (ii) the stages
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedZeroFreePathInputs rb r0 Ru Rt ctr wp ap wm am Nh H (constantCap c)
      (contSlack g c) e F e₀ F₀ M J A0 AR kb Ap Am A Ah b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the starting agreement
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (zeroFreeChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
            (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
          (buffer wp ap (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (buffer wm am (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 H (succ zero) (nodeStageOne g c T P x) x)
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
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x)) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (scalarAt T x) x))
      (inst3 (productProgram
          (headedFactor (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) (headHalf wp ap Nh)
            (headHalf wm am Nh)) H)
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  headed_agreement_free g s₀ c T P (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) wp ap wm am
    Nh H x Ag Ap Am A Ah b srcF clock hA
    (headed_zero_free_path K rb κ r0 Ru Wu Rt Wt μ ctr wp ap wm am Nh H (constantCap c) (contSlack g c)
      e F e₀ F₀ M U V J A0 AR Ag kb Ap Am A Ah b (scalarAt T x) (scalarAt P x) x he hF he₀ hF₀ hV hM hJ
      bnd hμ reach reach₀ reachJ reachJ₀ hA0 hAg steps path)
    (by rw [zero_free_program_at]; exact overlap)
    hu hv hw final room hT margin hc1

/-! ### The one-sided bound at the last centre -/

/-- **The one-sided bound of the untwisted root sum at the last centre of the headed
continuation, for the model without partial fractions at `s = 0` and without the scalar
inequality at the nodes** (`ZeroFreeModelHeaded.zero_free_headed_centre_upper` without `srcG`,
`unitAtNodes`, `scalar`). -/
theorem zero_free_headed_centre_upper_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ κa : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1)
    (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (f e F e₀ F₀ Mw J ll ld Aarg Wn Wd kl kv Bcn Bcd : PTm n)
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
  have both := headed_centre_free g s₀ c T P (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram)
    wp ap wm am Nh (anchorFamily κa lam) x Ag Ap Am A Ah b R Af AhT srcF clock
    hA path overlap hu hv hw final room hT margin hc1 hGT hHT hR capFT capHT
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

#print axioms headed_zero_free_agreement_free
#print axioms zero_free_headed_centre_upper_free

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeSegmentHeaded
