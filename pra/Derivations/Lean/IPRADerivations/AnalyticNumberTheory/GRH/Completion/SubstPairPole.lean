import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SubstPairLemmas
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockNodesPole

/-!
# The staged pole contradiction at the nodes, without the substitution hypothesis

`BlockNodesPole.nodes_pole_contradiction` with its syntactic hypothesis (0) `substPair` (that a
substitution commutes with `PrimeRemainderPairScale.pairScaleFloor`) discharged by
`SubstPairLemmas.subst_pair_scale_floor`. The same is done for the two intermediate results that
carry the hypothesis, `BlockNodesLift.lift_cutoff_with_places` and `BlockNodesLift.floor_at_packed`.

* `lift_cutoff_with_places`: `lift (cutoffWithPlaces s t) = cutoffWithPlaces (liftInputs s) (lift t)`;
* `floor_at_packed`: at the packed input `(k, x)` the lifted cutoff floor has the value of the
  cutoff floor of `s` at `x`;
* `nodes_pole_contradiction`: the finite pole contradiction on the stage family of
  `nodesGrid g s₀ cap extra T P`.

Not proved here: the hypotheses (i)–(v) of `BlockNodesPole.nodes_pole_contradiction`, unchanged
(the source guards `srcF`, `srcG` at the datum; `unitAtNodes`, `1 ≤ M` at the nodes; `scalar`, the
scalar inequality at the nodes; the germ inputs `germs`, `hC₀`, `initial`, `hC`, `hcan`, `germ`; the
quadrature overlap `overlap`; the pole test `hP`, `hc`, `witness`; the shift `hu`, `hv`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SubstPairPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualScheduleAssembly (germInputs onSchedule quadratureOverlap)
open ActualScheduleClock (capProgram demand degreeProgram)
open ActualScheduleFamily (stageGrid)
open ActualScheduleWindow (windowProgram)
open BlockNodesPole (nodesGrid nodesWindow scalarAtNodes)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SubstPairLemmas (subst_pair_scale_floor)

/-- **The lifted cutoff floor is the lift of the cutoff floor.** -/
theorem lift_cutoff_with_places (s : Inputs) (t : PTm 1) :
    lift (cutoffWithPlaces s t) = cutoffWithPlaces (liftInputs s) (lift t) :=
  BlockNodesLift.lift_cutoff_with_places subst_pair_scale_floor s t

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The lifted cutoff floor at a packed input** has the value of the cutoff floor at the datum. -/
theorem floor_at_packed (s : Inputs) (t : PTm 1) (k x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (cutoffWithPlaces (liftInputs s) (lift t)) (pairT k x) ≐
      scalarAt (cutoffWithPlaces s t) x :=
  BlockNodesLift.floor_at_packed subst_pair_scale_floor s t k x

/-- **The staged pole contradiction with the cofinal guards at the nodes**, without the
substitution hypothesis. -/
theorem nodes_pole_contradiction
    (g : Grid) (s₀ : Inputs) (M : PTm 1)
    (phase cap : PTm 2) (extra G : PTm 3) (T P : PTm 1) (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side: source guards at the datum, `1 ≤ M` and the scalar inequality at
    -- the nodes
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (nodesGrid g s₀ cap extra T P) (le one M)
      (nodesWindow g s₀ cap extra T P x) x)
    (scalar : Γ ⊢[PRAAx] scalarAtNodes g s₀ M cap extra T P x)
    -- (v) the shift
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    -- (ii) the germ inputs
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift (scalarAt T x)) (Syn.shift (scalarAt P x)) (succ (var 0))
          (Syn.shift x)) (Syn.shift x)))
    -- (iii) the quadrature overlap
    (overlap : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (quadratureOverlap (stageGrid (nodesGrid g s₀ cap extra T P))
        (windowProgram (stageGrid (nodesGrid g s₀ cap extra T P)) cap)
        degreeProgram (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift (scalarAt T x)) (Syn.shift (scalarAt P x)) (succ (var 0))
          (Syn.shift x)) (Syn.shift x)))
    -- (ii) the germ inputs at the stages zero and `T`
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) (scalarAt T x) (scalarAt P x) zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) (scalarAt T x) (scalarAt P x) zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid (nodesGrid g s₀ cap extra T P)))
        (argumentBody (stageGrid (nodesGrid g s₀ cap extra T P)))
        (inst3 degreeProgram zero (horizon (demand cap extra) (scalarAt T x) (scalarAt P x) zero x) x)
        (inst3 (windowProgram (stageGrid (nodesGrid g s₀ cap extra T P)) cap) zero
          (horizon (demand cap extra) (scalarAt T x) (scalarAt P x) zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) (scalarAt T x) (scalarAt P x) zero x) x)
      (horizon (demand cap extra) (scalarAt T x) (scalarAt P x) zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G (scalarAt T x) (scalarAt P x) x) (num 4) one B one)
    -- (iv) the pole test
    (hP : Γ ⊢[PRAAx] le (num 5) (scalarAt P x))
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (stageGrid (nodesGrid g s₀ cap extra T P)) cap) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid (nodesGrid g s₀ cap extra T P)))
          (argumentBody (stageGrid (nodesGrid g s₀ cap extra T P))))
        (inst3 (windowProgram (stageGrid (nodesGrid g s₀ cap extra T P)) cap) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  BlockNodesPole.nodes_pole_contradiction subst_pair_scale_floor g s₀ M phase cap extra G T P x B φ
    srcF srcG unitAtNodes scalar hu hv germs overlap hC₀ initial hC hcan germ hP hc witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SubstPairPole
