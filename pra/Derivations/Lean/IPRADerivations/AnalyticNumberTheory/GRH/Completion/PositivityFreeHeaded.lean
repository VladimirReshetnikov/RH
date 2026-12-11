import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundHeaded
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityFreeAgreement

/-!
# The headed continuation without the scalar inequality at the nodes

Notation of `HeadGermAgreement`, `HeadGermCentre` and `PositivityBoundHeaded`. Their theorems take
the node-wise guards `unitAtNodes`, `scalar` (the scalar inequality `scalarAtCutoff11` at every node
of the window `nodeWindow g s₀ c T P x` of the fixed grid) and the second source guard `srcG`, and
only pass them down to `AgreementEndpointNode.germ_join_agreement` and
`AgreementEndpointNode.node_join_final_positive11`, where they serve the positivity of the node
density alone. With `PositivityFreeAgreement` the theorems are restated without `unitAtNodes`,
`scalar`, `srcG` and without the program `M` (which occurs only in the two guards). Every other
hypothesis and every conclusion is copied unchanged; the proofs are those of the originals.

## Results (arbitrary terms, arbitrary context)

* `headed_agreement_free`: `HeadGermAgreement.headed_agreement`;
* `headed_pole_sum_agreement_free`: `HeadGermAgreement.headed_pole_sum_agreement`;
* `headed_centre_agreement_free`: `HeadGermCentre.headed_centre_agreement`;
* `headed_centre_free`: `HeadGermCentre.headed_centre`;
* `headed_centre_upper_free`: `PositivityBoundHeaded.headed_centre_upper`.

Not proved here: every other hypothesis of the originals, unchanged. In particular the starting
agreement `overlap` (the headed product of the stage one against the stage-zero window) is still a
hypothesis; nothing here says how it is obtained, and the identity of the node density with the
barrier minus the node remainder, on which a comparison of that window with a model rests
(`NodeDensityFixedBridge.node_density_share`), takes the near bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeHeaded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRealArithmetic (sign positive positiveTerms positive_zero)
open GaussianRationalHorner (evaluate qmul qzero canonical)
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
open AnchorGermProduct (truncatedProduct product_length)
open ModelJoinProduct (productProgram product_program_at)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarChart polar_chart_length)
open PoleSumStage (polarProgram polar_program_at pathSteps)
open PoleSumAnchor (anchorFamily anchor_family_at anchor_scaled_length)
open AgreementEndpointCentre (centrePoint centre_bounded agreement_at_real lastWindow lastPrecision)
open HeadGermFactor (headedTable)
open HeadGermStage (headHalf head_half_at headedFactor headed_factor_at headedPathInputs
  headed_wide_on_schedule)
open HeadGermAgreement (headedPolarPathInputs headed_polar_path)
open HeadGermCentre (lastDegree centre_unit half_centre_bound headed_value_at)
open PositivityBoundAbstract (upperNum upperDen)
open PositivityBoundCentre (centre_upper)
open PositivityBoundHeaded (headedErrorNum headedErrorDen headed_error_den_positive head_value_sign)
open PositivityFreeAgreement (node_join_final_positive_free germ_join_agreement_free)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The agreement -/

/-- **The agreement at the last stage with the headed model program `(G − Hp + Hm)·H`, without the
scalar inequality at the nodes** (`HeadGermAgreement.headed_agreement` without `srcG`,
`unitAtNodes`, `scalar`). -/
theorem headed_agreement_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (x Ag Ap Am A Ah b : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    -- (ii) the stages
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs G wp ap wm am Nh H (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    -- (ii) the starting agreement: the headed product of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable (inst3 G (succ zero) (nodeStageOne g c T P x) x)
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
      (inst3 (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H)
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  germ_join_agreement_free g s₀ c T P
    (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H) x srcF clock
    (headed_wide_on_schedule G wp ap wm am Nh H (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x hA path)
    (by rw [product_program_at]; exact product_length _ _ _ _ _)
    (by rw [product_program_at, headed_factor_at, head_half_at, head_half_at]; exact overlap)
    (by rw [product_program_at]; exact product_length _ _ _ _ _)
    hu hv hw final room hT margin hc1

/-- **The agreement at the last stage for the headed pole-sum model, without the scalar inequality
at the nodes** (`HeadGermAgreement.headed_pole_sum_agreement` without `srcG`, `unitAtNodes`,
`scalar`). -/
theorem headed_pole_sum_agreement_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3)
    (x e F Mw U V J Ag Ap Am A Ah b : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    -- (ii) the pole sum
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    -- (ii) the stages
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPolarPathInputs rb r0 Ru Rt ctr wp ap wm am Nh H (constantCap c)
      (contSlack g c) e F Mw J Ag Ap Am A Ah b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the starting agreement
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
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
          (headedFactor (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (headHalf wp ap Nh)
            (headHalf wm am Nh)) H)
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  headed_agreement_free g s₀ c T P (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) wp ap wm am Nh H
    x Ag Ap Am A Ah b srcF clock hA
    (headed_polar_path K rb q0 r0 Ru Wu Rt Wt μ ctr wp ap wm am Nh H (constantCap c) (contSlack g c)
      e F Mw U V J Ag Ap Am A Ah b (scalarAt T x) (scalarAt P x) x he hF hV bnd hμ reach hJ reachJ steps path)
    (by rw [polar_program_at]; exact overlap)
    hu hv hw final room hT margin hc1

/-! ### The last centre of the continuation -/

/-- **The headed model at the last centre, without the scalar inequality at the nodes**
(`HeadGermCentre.headed_centre_agreement` without `srcG`, `unitAtNodes`, `scalar`): the window
value `W_T(0)` is within `2^-(P(x) ∸ (d+1))` of the germ value of the headed model, and its real
part is nonnegative. -/
theorem headed_centre_agreement_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (x Ag Ap Am A Ah b : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs G wp ap wm am Nh H (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable (inst3 G (succ zero) (nodeStageOne g c T P x) x)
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
    Γ ⊢[PRAAx]
      distanceBounded (evaluate (lastWindow g s₀ c T P x) centrePoint)
        (evaluate (inst3 (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H)
          (scalarAt T x) (scalarAt P x) x) centrePoint)
        one (unit (lastPrecision T P x)) ⋏
      sign (fstT (evaluate (lastWindow g s₀ c T P x) centrePoint)) :=
  let pos := node_join_final_positive_free g s₀ c T P x srcF hv
  let both := agreement_at_real _ _ _ _ _ _ _ qzero
    (headed_agreement_free g s₀ c T P G wp ap wm am Nh H x Ag Ap Am A Ah b srcF clock hA
      path overlap hu hv hw final room hT margin hc1)
    pos.andE₁ pos.andE₂ positive_zero centre_bounded
  .andI both.andE₁ both.andE₂.andE₂

/-- **The window value at the last centre against the model value minus the anchored head, without
the scalar inequality at the nodes** (`HeadGermCentre.headed_centre` without `srcG`, `unitAtNodes`,
`scalar`). -/
theorem headed_centre_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs G wp ap wm am Nh H (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable (inst3 G (succ zero) (nodeStageOne g c T P x) x)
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
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    -- the two factors at the last stage
    (hGT : Γ ⊢[PRAAx] length (inst3 G (scalarAt T x) (scalarAt P x) x) ≐ succ (lastDegree T P x))
    (hHT : Γ ⊢[PRAAx] length (inst3 H (scalarAt T x) (scalarAt P x) x) ≐ succ (lastDegree T P x))
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capFT : Γ ⊢[PRAAx] diskCap
      (headedTable (inst3 G (scalarAt T x) (scalarAt P x) x)
        (buffer wp ap (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x))
        (buffer wm am (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x)) (lastDegree T P x))
      R one Af one)
    (capHT : Γ ⊢[PRAAx] diskCap (inst3 H (scalarAt T x) (scalarAt P x) x) R one AhT one) :
    Γ ⊢[PRAAx]
      distanceBounded (evaluate (lastWindow g s₀ c T P x) centrePoint)
        (qsub
          (qmul (evaluate (inst3 G (scalarAt T x) (scalarAt P x) x) centrePoint)
            (evaluate (inst3 H (scalarAt T x) (scalarAt P x) x) centrePoint))
          (qmul
            (qsub
              (evaluate (buffer wp ap (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x)) centrePoint)
              (evaluate (buffer wm am (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x)) centrePoint))
            (evaluate (inst3 H (scalarAt T x) (scalarAt P x) x) centrePoint)))
        (one*((one*one)*unit (succ (lastDegree T P x)))+
          monus (lastDegree T P x+lastDegree T P x) (lastDegree T P x)*(Af*AhT)*unit (lastPrecision T P x))
        (unit (lastPrecision T P x)*((one*one)*unit (succ (lastDegree T P x)))) ⋏
      sign (fstT (evaluate (lastWindow g s₀ c T P x) centrePoint)) :=
  let ag := headed_centre_agreement_free g s₀ c T P G wp ap wm am Nh H x Ag Ap Am A Ah b srcF clock
    hA path overlap hu hv hw final room hT margin hc1
  .andI
    (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ (unit_positive _)
      (by ipra_pos [unit_positive _])
      (by simpa only [product_program_at, headed_factor_at, head_half_at] using ag.andE₁)
      (headed_value_at _ _ _ _ _ centrePoint R Af AhT hGT
        (PrimeRemainderLaplaceCoefficientBuffer.buffer_length _ _ _ _ _)
        (PrimeRemainderLaplaceCoefficientBuffer.buffer_length _ _ _ _ _) hHT hR capFT capHT centre_unit))
    ag.andE₂

/-! ### The one-sided bound at the last centre -/

/-- **The one-sided bound of the untwisted root sum at the last centre of the headed continuation,
without the scalar inequality at the nodes** (`PositivityBoundHeaded.headed_centre_upper` without
`srcG`, `unitAtNodes`, `scalar`). -/
theorem headed_centre_upper_free (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1)
    (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (κ f e F Mw J ll ld Aarg Wn Wd kl kv Bcn Bcd : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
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
  have both := headed_centre_free g s₀ c T P (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram)
    wp ap wm am Nh (anchorFamily κa lam) x Ag Ap Am A Ah b R Af AhT srcF clock
    hA path overlap hu hv hw final room hT margin hc1 hGT hHT hR capFT capHT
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

#print axioms headed_agreement_free
#print axioms headed_pole_sum_agreement_free
#print axioms headed_centre_agreement_free
#print axioms headed_centre_free
#print axioms headed_centre_upper_free

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeHeaded
