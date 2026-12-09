import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockNodesJoin

/-!
# The normalised joined continuation with the node inputs discharged

`OneBlockNodesJoin.one_block_nodes_contradiction` is the current top theorem of the continuation:
the anchored pole contradiction on the one-block grid `g' = kernelGrid g c T P` with the
configuration `s' = logInputs g s₀ c T P`, with the node comparison (group (iii)) derived. Its
stage-zero hypotheses are contradictory by themselves (`JoinNoGoGerms.join_no_go_of_germs`): the
anchored weights carry the mass `≥ 2^(r/2 - O(T u))` on the first `2 · 2^(c+r)` nodes, while
`initial` and the stage-zero germ cap bound it by `2(c+1)`, and the anchor exponent `r` grows with
`c`.

Here the same theorem is proved for the **normalised weights** `w̃_i = w_i · 2^(-ν(x))`, for an
arbitrary program `ν` of the datum (`NormalisedJoinStep.scaledBody`):

`normalised_join_contradiction`: every formula `φ` from the hypotheses of
`one_block_nodes_contradiction`, verbatim, except that `initial` (the stage-zero agreement of the
Taylor polynomial of the quadrature with the germ `C₀`) and `witness` (the pole test at the stage
`T`) are stated for the normalised quadrature `normJoinWeight ν g' s' c T P`.

Nothing else changes: the grid, the anchor `r`, the demands `contDemand g c`, `nextDemand`,
`firstDemand`, the windows, the degrees and the node precisions do not read the weights and so do
not read `ν`. In particular `ν` may be chosen after `r`, e.g. `ν = r + κ` with `κ` a program of
`u, v, T` and the density bound (`NormalisedJoinNoGo` for the arithmetic): the germs `G`, their cap
`c` and the pole test are then read on the normalised scale.

The node comparison is derived exactly as in `OneBlockNodesJoin` (`schedule_nodes`): it is a
statement about kernel samples, homogeneous in the weights, and is transported to the normalised
weights at the same precision (`NormalisedJoinStep.scaled_nodes`).

Not proved here (explicit hypotheses of `normalised_join_contradiction`): (i) the determinant side
`srcF`, `srcG`, `unitAtNodes`, `scalar`; (ii) the germs `germs`, `hC₀`, the normalised `initial`,
`hC`, `hcan`, `germ`; (iv) the pole test `hc` and the normalised `witness`; (v) the guards `hu`,
`hv`, `hw`, `final`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinTop

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleFamily (stageGrid)
open BlockNodesGuard (demand_floor)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack slackOffset)
open MomentCapsSchedule (capLength)
open ContinuationAssembly (saturatedGrid contSlack contDemand nextDemand firstDemand)
open OneBlockRows (oneOrder one_block_inputs)
open OneBlockJoinClock (clock_room clock_anchor_room)
open OneBlockJoin (joinBound joinInputs joinGrid joinAnchor joinAnchored joinWindowProgram joinArgument joinWindow)
open WindowGuardsPole (final_large)
open OneBlockNodesStage (schedule_nodes)
open OneBlockNodesHorizon (schedule_horizon)
open OneBlockNodesClocks (kernelGrid logInputs log_clock_paid kernel_clock_paid)
open NormalisedJoinPole (normJoinWeight norm_one_block_contradiction)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The normalised joined continuation.** `one_block_nodes_contradiction` with the weights of the
anchored quadrature multiplied by `2^(-ν(x))` in `initial` and `witness`; all other hypotheses
verbatim. -/
theorem normalised_join_contradiction (ν : PTm 1) (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G : PTm 3) (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) (le one M)
      (joinWindow (kernelGrid g c T P) (logInputs g s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (joinInputs (kernelGrid g c T P) (logInputs g s₀ c T P) c T P))
        (lift (oneOrder (saturatedGrid (kernelGrid g c T P) T) (joinBound (kernelGrid g c T P) c T P))) M)
      (joinWindow (kernelGrid g c T P) (logInputs g s₀ c T P) c T P x) x)
    -- (ii) the germs (of the normalised quadrature)
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs G (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (normJoinWeight ν (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
        (joinArgument (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) zero (firstDemand g c T P x) x)
        (pairT zero x))
      (inst3 G zero (firstDemand g c T P x) x) (firstDemand g c T P x))
    (hC : Γ ⊢[PRAAx] length (inst3 G (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G (scalarAt T x) (scalarAt P x) x) (num 4) one B one)
    -- (iv) the pole test (on the normalised quadrature)
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (normJoinWeight ν (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
          (joinArgument (kernelGrid g c T P) (logInputs g s₀ c T P) c T P))
        (inst3 (joinWindowProgram (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x)) :
    Γ ⊢[PRAAx] φ := by
  have inputs := one_block_inputs (saturatedGrid (kernelGrid g c T P) T) (joinInputs (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
    (joinBound (kernelGrid g c T P) c T P) M x srcF srcG unitAtNodes scalar hv
  have ready : Γ ⊢[PRAAx] sourceReady (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) x := inputs.andE₁
  have hF := demand_floor (Γ := Γ) (constantCap c) (contSlack (kernelGrid g c T P) c) T P x
  have horizon := schedule_horizon (saturatedGrid (kernelGrid g c T P) T) (logInputs g s₀ c T P)
    (joinBound (kernelGrid g c T P) c T P) (constantCap c)
    (taylorSlack (constantCap c) (stageGrid (joinAnchored (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)) (capLength c))
    (scalarAt T x) (scalarAt P x) x hF
  have both := schedule_nodes (joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P)
    (joinAnchor (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) c (scalarAt T x) (scalarAt P x) x ready
    (clock_room (saturatedGrid (kernelGrid g c T P) T) (logInputs g s₀ c T P) (joinBound (kernelGrid g c T P) c T P) x)
    (clock_anchor_room (saturatedGrid (kernelGrid g c T P) T) (logInputs g s₀ c T P) (joinBound (kernelGrid g c T P) c T P) x)
    hu hv hw (final_large g c (scalarAt P x) x final) horizon
    (log_clock_paid g s₀ c T P x) (kernel_clock_paid g s₀ c T P x)
  exact norm_one_block_contradiction ν (kernelGrid g c T P) (logInputs g s₀ c T P) M c T P phase G x B φ
    srcF srcG unitAtNodes scalar germs hC₀ initial hC hcan germ
    (.allI (.impI (.impI (both.allOpen.wk.wk.impE Prf.hyp1).andE₂)))
    (.allI (.impI (both.allOpen.wk.impE Prf.hyp0).andE₁))
    hc witness hu hv final

#print axioms normalised_join_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinTop
