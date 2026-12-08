import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockCoverDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockCoverGuard

/-!
# The staged pole contradiction fed by the cofinal near bound

This is the first theorem in which the determinant side of the completion feeds the zero-exclusion
mechanism. The scalar inequality `T ≤ W + 10·U` of `TerminalScalarReduction` (in the form
`NearRowsCofinal.scalarAtCutoff`, at the cutoff coordinate of the packed input) gives, through the
cofinal near bound on one scale block (`NearRowsBlockGrid.near_rows_of_block`), the near rows of
the block grid; through the stage family (`BlockCoverStage`, `BlockCoverDensity`) these are the
density inputs of every stage of the concrete schedule; and the finite pole argument
`ActualScheduleAssembly.concrete_pole_contradiction` turns the stage inputs and a certified lower
bound for a phase-modulated quadrature into a contradiction.

## The data

`g₀ : Grid` (node geometry, clocks, kernel, shift, near order, cap `g₀.source.cutoff`), a
configuration `s₀`, a representative cutoff program `n₀`, and `bg = blockGrid g₀ s₀ n₀`. The grid of
the continuation is the stage family `stageGrid bg`. On the schedule with cap `cap`, slack `extra`,
final stage `T` and final demand `P`, the stage zero has the argument floor `F₀` and the largest
window `W₀ = 2 ^ d · b` with `d = baseDoublings bg F₀ x` (`BlockCoverFloor`); every window of the
schedule is a prefix of `W₀`.

## Results

* `block_largest_rows`: `nearRows bg W₀ x` from the hypotheses of the cofinal bound and the block
  guards for the window `W₀`;
* `block_pole_contradiction`: `concrete_pole_contradiction` for `stageGrid bg`, with `density`,
  `hs`, `hn` and `guards` replaced as below;
* `first_block_pole_contradiction`: the same for the representative `n₀ = firstCutoff g₀` (the first
  node cutoff), for which the block guard `low` holds with no hypothesis.

## The remaining hypotheses of `block_pole_contradiction`, classified

(i) Scalar inequality and source guards (the determinant side), in the context `[Q]` of a guard
  formula `Q` of the packed input `(k, x)`: `srcF`, `srcG` (the two source guards of the lifted
  configuration), `large` (the cutoff floor `cutoffWithPlaces ≤ k`), `hM : 1 ≤ M` and `scalar`
  (`scalarAtCutoff`, the inequality `T ≤ W + 10·U` at the cutoff `k`); and `guard`: `Q` at the
  packed input of every node `i < W₀`.

(ii) Germ inputs: `germs` on the schedule; `hC₀`, `initial` at the stage zero; `hC`, `hcan`, `germ`
  at the stage `T`. Unchanged from `concrete_pole_contradiction`.

(iii) Quadrature overlap: `overlap` on the schedule, for `stageGrid bg`. Unchanged; it needs the
  recentering estimate of the kernel described in `ActualScheduleAssembly`.

(iv) Pole test: `hP : 5 ≤ P`, `hc`, `witness`. Unchanged.

(v) Arithmetic guards on the grid and the block, at the base datum `x` only:
  * `ready : sourceReady bg x`: grid clock below the log clock, positive modulus and shift
    denominator, and the mesh of the frozen configuration equal to the mesh of the log clock of
    `g₀`. It ties the log clock of `g₀` to the scale of the block, a design choice of `g₀`;
  * `room : gridRoom bg F₀ x`: `1 ≤ u₀` and `2 · 2 ^ d · (b · m) ≤ H!`, with `H` the factorial
    horizon of the frozen configuration. It bounds the largest demand by the horizon of the block
    and is not implied by the cofinal hypotheses;
  * `cutoffCap : k₀ + 2 ^ d ≤ cutoff(x)`: the cap `g₀.source.cutoff` covers the last node;
  * `low : 2 ^ (e J) ≤ k₀` (`blockLow`): holds with no hypothesis for `n₀ = firstCutoff g₀`
    (`first_block_pole_contradiction`), and is kept for a general representative;
  * `startRoom : 2 k₀ < 2 ^ (e (J + 1))` (`blockHigh`): the first node cutoff lies in the lower half
    of the range below the block end;
  * `demandRoom : d + 1 ≤ e (J + 1)`: the largest window has fewer doublings than the exponent of
    the block end, `e = 62501 + 214 (nearOrder + 1)`. It follows from `d + 1 ≤ 62501`
    (`BlockCoverGuard.room_of_small`) in every block. In general it is not implied by the other
    data: `d` grows with the largest demand `F₀` of the schedule, while `e (J + 1)` grows with the
    representative cutoff, so it requires the first node cutoff to be at least about `2 ^ (d - e)`.

`startRoom` and `demandRoom` replace the guard `high` of `near_rows_of_block` at the largest window
(`BlockCoverGuard.block_high`); the near rows of shorter windows are prefixes, so no guard is
needed at the other stages. The stage datum does not break the block argument: the node cutoffs,
the source, the centres and the near order of `stageGrid bg` at `(t, x)` are those of `bg` at `x`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualScheduleAssembly (germInputs onSchedule quadratureOverlap)
open ActualScheduleClock (capProgram demand degreeProgram)
open ActualScheduleFamily (baseDoublings stageGrid)
open ActualScheduleWindow (windowProgram)
open BlockCoverDensity (largestWindow stage_pole_contradiction)
open BlockCoverFloor (gridRoom scheduleFloor)
open BlockCoverGuard (block_window_near firstCutoff first_cutoff_low)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open NearRowsBlockGrid (blockExponent blockGrid blockHigh blockIndex blockLow blockOrder lift liftInputs)
open NearRowsCofinal (cutoffCoordinate guardRows scalarAtCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody integerCutoff nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The number of doublings `d` of the largest window of the schedule on the block grid. -/
abbrev largestDoublings (g₀ : Grid) (s₀ : Inputs) (n₀ : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (T P x : PTm n) : PTm n :=
  baseDoublings (blockGrid g₀ s₀ n₀) (scheduleFloor cap extra T P zero x) x

/-- **The near rows of the block grid on the largest window of the schedule.** -/
theorem block_largest_rows (g₀ : Grid) (s₀ : Inputs) (n₀ M : PTm 1) (Q : Fm PTm 1)
    (cap : PTm 2) (extra : PTm 3) (T P x : PTm n)
    (srcF : [Q] ⊢[PRAAx] source (liftInputs s₀).leftModulus (liftInputs s₀).twist)
    (srcG : [Q] ⊢[PRAAx] source (liftInputs s₀).rightModulus (liftInputs s₀).twist)
    (large : [Q] ⊢[PRAAx]
      le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g₀))) cutoffCoordinate)
    (hM : [Q] ⊢[PRAAx] le one M)
    (scalar : [Q] ⊢[PRAAx] scalarAtCutoff (liftInputs s₀) (lift (blockOrder g₀)) M)
    (guard : Γ ⊢[PRAAx] guardRows (blockGrid g₀ s₀ n₀) Q
      (largestWindow (blockGrid g₀ s₀ n₀) cap extra T P x) x)
    (cutoffCap : Γ ⊢[PRAAx] le
      (integerCutoff (blockGrid g₀ s₀ n₀) zero x+pw two (largestDoublings g₀ s₀ n₀ cap extra T P x))
      (scalarAt g₀.source.cutoff x))
    (low : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) (integerCutoff (blockGrid g₀ s₀ n₀) zero x))
    (startRoom : Γ ⊢[PRAAx]
      lt (two*integerCutoff (blockGrid g₀ s₀ n₀) zero x) (blockHigh g₀ n₀ x))
    (demandRoom : Γ ⊢[PRAAx] le (succ (largestDoublings g₀ s₀ n₀ cap extra T P x))
      (blockExponent g₀ x*succ (blockIndex g₀ n₀ x))) :
    Γ ⊢[PRAAx] nearRows (blockGrid g₀ s₀ n₀) (largestWindow (blockGrid g₀ s₀ n₀) cap extra T P x) x :=
  block_window_near g₀ s₀ n₀ M Q srcF srcG large hM scalar
    (largestDoublings g₀ s₀ n₀ cap extra T P x) x cutoffCap guard low startRoom demandRoom

/-- **The finite pole argument on the stage family of a block grid, fed by the cofinal near
bound.** `concrete_pole_contradiction` for `stageGrid (blockGrid g₀ s₀ n₀)`, with the density inputs
on the schedule and at the stage `T` and the grid guards on the schedule derived from (i) the
hypotheses of the cofinal near bound (scalar inequality and source guards) under `Q` and `Q` at the
nodes of the largest window, and (v) the arithmetic guards `ready`, `room`, `cutoffCap`, `low`,
`startRoom`, `demandRoom` at the base datum. The germ inputs (ii), the quadrature overlap (iii) and
the pole test (iv) are those of `concrete_pole_contradiction`. -/
theorem block_pole_contradiction (g₀ : Grid) (s₀ : Inputs) (n₀ M : PTm 1) (Q : Fm PTm 1)
    (phase cap : PTm 2) (extra G : PTm 3) (T P x B : PTm n) (φ : Fm PTm n)
    -- (i) the scalar inequality and the source guards
    (srcF : [Q] ⊢[PRAAx] source (liftInputs s₀).leftModulus (liftInputs s₀).twist)
    (srcG : [Q] ⊢[PRAAx] source (liftInputs s₀).rightModulus (liftInputs s₀).twist)
    (large : [Q] ⊢[PRAAx]
      le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g₀))) cutoffCoordinate)
    (hM : [Q] ⊢[PRAAx] le one M)
    (scalar : [Q] ⊢[PRAAx] scalarAtCutoff (liftInputs s₀) (lift (blockOrder g₀)) M)
    (guard : Γ ⊢[PRAAx] guardRows (blockGrid g₀ s₀ n₀) Q
      (largestWindow (blockGrid g₀ s₀ n₀) cap extra T P x) x)
    -- (v) the arithmetic guards on the grid and the block
    (ready : Γ ⊢[PRAAx] sourceReady (blockGrid g₀ s₀ n₀) x)
    (room : Γ ⊢[PRAAx] gridRoom (blockGrid g₀ s₀ n₀) (scheduleFloor cap extra T P zero x) x)
    (cutoffCap : Γ ⊢[PRAAx] le
      (integerCutoff (blockGrid g₀ s₀ n₀) zero x+pw two (largestDoublings g₀ s₀ n₀ cap extra T P x))
      (scalarAt g₀.source.cutoff x))
    (low : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) (integerCutoff (blockGrid g₀ s₀ n₀) zero x))
    (startRoom : Γ ⊢[PRAAx]
      lt (two*integerCutoff (blockGrid g₀ s₀ n₀) zero x) (blockHigh g₀ n₀ x))
    (demandRoom : Γ ⊢[PRAAx] le (succ (largestDoublings g₀ s₀ n₀ cap extra T P x))
      (blockExponent g₀ x*succ (blockIndex g₀ n₀ x)))
    -- (ii) the germ inputs
    (germs : Γ ⊢[PRAAx] onSchedule T
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    -- (iii) the quadrature overlap
    (overlap : Γ ⊢[PRAAx] onSchedule T
      (quadratureOverlap (stageGrid (blockGrid g₀ s₀ n₀)) (windowProgram (stageGrid (blockGrid g₀ s₀ n₀)) cap)
        degreeProgram (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    -- (ii) the germ inputs at the stages zero and `T`
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid (blockGrid g₀ s₀ n₀))) (argumentBody (stageGrid (blockGrid g₀ s₀ n₀)))
        (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram (stageGrid (blockGrid g₀ s₀ n₀)) cap) zero (horizon (demand cap extra) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x) (horizon (demand cap extra) T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    -- (iv) the pole test
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (stageGrid (blockGrid g₀ s₀ n₀)) cap) T P x)
      (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid (blockGrid g₀ s₀ n₀)))
          (argumentBody (stageGrid (blockGrid g₀ s₀ n₀))))
        (inst3 (windowProgram (stageGrid (blockGrid g₀ s₀ n₀)) cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  stage_pole_contradiction (blockGrid g₀ s₀ n₀) phase cap extra G T P x B φ ready
    (block_largest_rows g₀ s₀ n₀ M Q cap extra T P x srcF srcG large hM scalar guard cutoffCap low
      startRoom demandRoom)
    room germs overlap hC₀ initial hC hcan germ hP hc witness

/-- **The same with the first node cutoff as the representative of the block.** The block guard
`low` holds with no hypothesis. -/
theorem first_block_pole_contradiction (g₀ : Grid) (s₀ : Inputs) (M : PTm 1) (Q : Fm PTm 1)
    (phase cap : PTm 2) (extra G : PTm 3) (T P x B : PTm n) (φ : Fm PTm n)
    (srcF : [Q] ⊢[PRAAx] source (liftInputs s₀).leftModulus (liftInputs s₀).twist)
    (srcG : [Q] ⊢[PRAAx] source (liftInputs s₀).rightModulus (liftInputs s₀).twist)
    (large : [Q] ⊢[PRAAx]
      le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g₀))) cutoffCoordinate)
    (hM : [Q] ⊢[PRAAx] le one M)
    (scalar : [Q] ⊢[PRAAx] scalarAtCutoff (liftInputs s₀) (lift (blockOrder g₀)) M)
    (guard : Γ ⊢[PRAAx] guardRows (blockGrid g₀ s₀ (firstCutoff g₀)) Q
      (largestWindow (blockGrid g₀ s₀ (firstCutoff g₀)) cap extra T P x) x)
    (ready : Γ ⊢[PRAAx] sourceReady (blockGrid g₀ s₀ (firstCutoff g₀)) x)
    (room : Γ ⊢[PRAAx] gridRoom (blockGrid g₀ s₀ (firstCutoff g₀)) (scheduleFloor cap extra T P zero x) x)
    (cutoffCap : Γ ⊢[PRAAx] le
      (integerCutoff (blockGrid g₀ s₀ (firstCutoff g₀)) zero x+
        pw two (largestDoublings g₀ s₀ (firstCutoff g₀) cap extra T P x))
      (scalarAt g₀.source.cutoff x))
    (startRoom : Γ ⊢[PRAAx]
      lt (two*integerCutoff (blockGrid g₀ s₀ (firstCutoff g₀)) zero x) (blockHigh g₀ (firstCutoff g₀) x))
    (demandRoom : Γ ⊢[PRAAx] le (succ (largestDoublings g₀ s₀ (firstCutoff g₀) cap extra T P x))
      (blockExponent g₀ x*succ (blockIndex g₀ (firstCutoff g₀) x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (overlap : Γ ⊢[PRAAx] onSchedule T
      (quadratureOverlap (stageGrid (blockGrid g₀ s₀ (firstCutoff g₀)))
        (windowProgram (stageGrid (blockGrid g₀ s₀ (firstCutoff g₀))) cap)
        degreeProgram (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid (blockGrid g₀ s₀ (firstCutoff g₀))))
        (argumentBody (stageGrid (blockGrid g₀ s₀ (firstCutoff g₀))))
        (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram (stageGrid (blockGrid g₀ s₀ (firstCutoff g₀))) cap) zero
          (horizon (demand cap extra) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x) (horizon (demand cap extra) T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (stageGrid (blockGrid g₀ s₀ (firstCutoff g₀))) cap) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid (blockGrid g₀ s₀ (firstCutoff g₀))))
          (argumentBody (stageGrid (blockGrid g₀ s₀ (firstCutoff g₀)))))
        (inst3 (windowProgram (stageGrid (blockGrid g₀ s₀ (firstCutoff g₀))) cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  block_pole_contradiction g₀ s₀ (firstCutoff g₀) M Q phase cap extra G T P x B φ srcF srcG large hM
    scalar guard ready room cutoffCap (first_cutoff_low g₀ s₀ x) startRoom demandRoom germs overlap
    hC₀ initial hC hcan germ hP hc witness

#print axioms block_largest_rows
#print axioms block_pole_contradiction
#print axioms first_block_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverPole
