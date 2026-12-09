import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenTop
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OffAxisTest

/-!
# The node-source continuation with the off-axis test on the continued germ

`ScalarElevenTop.node_join_contradiction11` derives every formula from the hypotheses of the
node-source continuation with a fixed anchor and the scalar inequality `T ≤ W + 11·U` at the nodes.
Its pole test is the finite lower bound `witness`

  `|Σ_{i<N_T} c_i w̃_i E_{d+1}(a_i)| ≥ 2(B+1)+1`

for the window `N_T` of the stage `T(x)`, the normalised node-source weights `w̃_i`
(`NodeJoinMass.nodeJoinWeight`), the node-source Taylor arguments `a_i`
(`NodeJoinMass.nodeJoinArgument`), the degree `d` of the last germ, and phases `c_i` with
`|c_i| ≤ 1` (`hc`), all read at the stage datum `(T(x), x)`.

* `node_join_contradiction_germ`: the same theorem with `witness` replaced by the off-axis test
  `OffAxisTest.germTest` on a germ `Q` and a point `z`: `|Q(z)| ≥ 2(B+1)+3`, and the rotated
  window `Σ_{i<N_T} (c_i w̃_i) E_{d+1}(a_i)` agrees with `Q(z)` within one. The proof is
  `node_join_contradiction11` composed with `OffAxisTest.witness_of_germ_test`.

What `germTest` asserts mathematically: with `c_i = e^{iτ a_i}`, the rotated window is the finite
transform of the stage-`T` window at the point at displacement one from the off-axis center at
height `τ` (up to the truncation of the exponential at the order `d+1`); `Q` is the germ of the
continued transform `Ψ` about that center. The test says that `Ψ` is large there (above the
positivity bound `2(B+1)` of every rotated window, `FinitePolePilotBox.phase_cap`) while the
window still agrees with it. Such a point cannot lie in the disk of radius four of the stage-`T`
germ (`OffAxisTest.final_disk_test_refuted`): `Q` is a germ off the real axis.

Not proved here: the hypotheses of `node_join_contradiction11` other than `witness`, namely
(i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar`; (ii) `germsPos`, `hC₁`, `overlap`, `hC`,
`hcan`, `germ`; (iv) `hc` (the phases have norm at most one); (v) `hu`, `hv`, `hw`, `final`,
`room`, `hT`, `margin`, `hc1`; and the off-axis test `test`: (1) the lower bound
`|Q(z)| ≥ 2(B+1)+3` of the continued germ, which the L-function side must supply from a zero off
the critical line, and (2) the agreement within one of the rotated window with `Q(z)`, which a
vertical chain of disks from the stage-`T` disk to the off-axis center must supply.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OffAxisTop

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand nextDemand)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeSelfGerm nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open ScalarElevenTop (node_join_contradiction11)
open OffAxisTest (germTest witness_of_germ_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The node-source continuation with a fixed anchor and the off-axis test.** Every formula `φ`
follows from the hypotheses of `ScalarElevenTop.node_join_contradiction11`, with the finite pole
test `witness` replaced by the off-axis test `germTest` on a germ `Q` at a point `z`, for the
rotated stage-`T` window at displacement one. -/
theorem node_join_contradiction_germ (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G' : PTm 3) (x B Q z : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the germs: the stages `0 < t < T(x)`, the stage-one inputs, the stage `T(x)`
    (germsPos : Γ ⊢[PRAAx] onSchedule (scalarAt T x) (lt zero (var 0) ⟶
      wideGermInputs (nodeSelfGerm g s₀ c T P G') (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x)
        (Syn.shift x)))
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    (hC : Γ ⊢[PRAAx] length (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (num 4) one B one)
    -- (iv) the phases and the off-axis test on the continued germ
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
  node_join_contradiction11 g s₀ M c T P phase G' x B φ srcF srcG clock unitAtNodes scalar germsPos hC₁ overlap
    hC hcan germ hc (witness_of_germ_test _ _ _ _ _ _ Q z B test) hu hv hw final room hT margin hc1

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OffAxisTop
