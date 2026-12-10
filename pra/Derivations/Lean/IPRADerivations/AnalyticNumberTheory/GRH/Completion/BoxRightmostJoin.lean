import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BoxRightmostPath
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinTop

/-!
# The node-source continuation with the separations of its path read off at the last centre

`ModelJoinTop.model_join_contradiction_path` asks, in its hypotheses `path` and `farT`, the
separations `e/F` of every centre `σ_t + r0` of the stage path from every entry of the two root
lists and from the pole `rb`. The path is real and runs to the left
(`BoxRightmostPath.join_centre_height`, `join_centre_order`), so the separations follow from three
gaps at the LAST centre `c_T = σ_T + r0` (`BoxRightmostPath.join_path_of_gaps`,
`join_stage_apart`), in the box `|im (r0 − r)| ≤ H/S` about the height of the path:

* `gapU`: `re (c_T − Ru_k) ≥ e/F`, `k = boxRightmost Ru Ku r0 H S` the rightmost untwisted root in
  the box (roots outside the box are at distance `> H/S ≥ e/F` from the path);
* `leftT`, `gapT`: no twisted root in the box has real part `> re b`, and `re (c_T − b) ≥ e/F`
  (if no twisted root is in the box, `BoxRightmostApart.left_of_avoids` gives `leftT` for every
  `b`);
* `gapB`: `re (c_T − rb) ≥ e/F`.

`model_join_contradiction_gaps` is `model_join_contradiction_path` with `path` and `farT` replaced
by these hypotheses, `1 ≤ S`, `length Ru ≤ Ku + 1`, `e·S ≤ F·H`, and `rest`
(`BoxRightmostPath.joinRestInputs`: the clauses of `path` other than the separations — the cap `L`
of the polynomial part, `N ≤ c(x)` and the two degree conditions at every stage `0 < t < T`).

Not proved here: every other hypothesis of `model_join_contradiction_path`, unchanged (see the
module documentation of `ModelJoinTop`, section 6), and the hypotheses listed above.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded qsub)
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
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open OffAxisTest (germTest)
open ChartDictionaryAffine (centreCap)
open WeightedContourTables (polyTable)
open WeightedContourNode (residue)
open ModelGermChart (modelChart)
open AgreementChainModel (modelCap)
open ModelJoinPath (joinCentre joinScale)
open ModelJoinTop (model_join_contradiction_path)
open BoxRightmostGap (gapAbove)
open BoxRightmostSearch (boxRightmost)
open BoxRightmostApart (boxLeftOf)
open BoxRightmostPath (joinRestInputs join_path_of_gaps join_stage_apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The node-source continuation with the germs of the rational model, the separations of the
stage path read off at its last centre.** -/
theorem model_join_contradiction_gaps (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (K rb κ f r0 Ru Rt : PTm 1) (x B Q z e F Mr L LT J Ku b H S : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the model along the stage path
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) Mr one)
    (reach : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator x*num 32*(two*F)) (e*(scalarAt g.shiftDenominator x*one)))
    (hJ : Γ ⊢[PRAAx] le two J)
    (reachJ : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator x*(J*F)) (e*(scalarAt g.shiftDenominator x*num 8)))
    -- (ii) the separations, at the last centre
    (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le (length (inst1 Ru x)) (succ Ku))
    (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (gapU : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) (scalarAt T x) x)
      (entry (inst1 Ru x) (boxRightmost (inst1 Ru x) Ku (inst1 r0 x) H S)))) e F)
    (leftT : Γ ⊢[PRAAx] boxLeftOf (inst1 Rt x) (inst1 r0 x) b H S)
    (gapT : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) (scalarAt T x) x) b)) e F)
    (gapB : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) (scalarAt T x) x) (inst1 rb x))) e F)
    -- (ii) the clauses of the path other than the separations
    (rest : Γ ⊢[PRAAx] joinRestInputs g K rb κ f r0 Ru Rt (constantCap c) (contDemand g c) e F Mr L J
      (scalarAt T x) (scalarAt P x) x)
    (capPT : Γ ⊢[PRAAx] centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x))
      (inst2 (joinCentre g r0) (scalarAt T x) x) e (two*F) LT one)
    (hB : Γ ⊢[PRAAx] le (modelCap (inst1 Ru x) (inst1 Rt x) e F Mr LT) (B*e))
    -- (ii) the starting agreement: the model chart of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
        (inst2 (joinCentre g r0) (succ zero) x) (inst1 (joinScale g) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    -- (iv) the phases and the off-axis test
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (test : Γ ⊢[PRAAx] germTest phase (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x) Q z B)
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
    Γ ⊢[PRAAx] φ :=
  model_join_contradiction_path g s₀ M c T P phase K rb κ f r0 Ru Rt x B Q z e F Mr L LT J φ srcF srcG
    clock unitAtNodes scalar he hF hres reach hJ reachJ
    (join_path_of_gaps g K rb κ f r0 Ru Rt (constantCap c) (contDemand g c) e F Mr L J (scalarAt T x)
      (scalarAt P x) x Ku b H S hw hv hF hS hN heH gapU leftT gapT gapB rest)
    (join_stage_apart g r0 (inst1 rb x) (inst1 Ru x) (inst1 Rt x) Ku b (scalarAt T x) (scalarAt T x) x
      e F H S hw hv hF hS hN heH (le_refl _) gapU leftT gapT gapB)
    capPT hB overlap hc test hu hv hw final room hT margin hc1

#print axioms model_join_contradiction_gaps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostJoin
