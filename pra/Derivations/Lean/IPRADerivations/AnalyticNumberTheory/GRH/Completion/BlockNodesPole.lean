import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockNodesGuard

/-!
# The staged pole contradiction with the cofinal guards supplied at the nodes

This is `BlockGridPole.chosen_pole_contradiction` for the choices of `BlockNodesGuard`:

* the demand bound `F = demandProgram cap extra T P`, the argument floor of the stage zero of the
  schedule read as a program of the datum (so the demand-bound hypothesis `hF` is gone);
* the block floor `L = blockFloor g s₀ = cutoffWithPlaces s₀ (j + 1)`, so that every node cutoff
  of the window lies above the cutoff floor of the cofinal near bound;
* the guard `Q = cofinalGuard g s₀ M`, the conjunction of the five hypotheses of the cofinal near
  bound at the packed input.

The grid is `nodesGrid g s₀ cap extra T P = frozenGrid g s₀ F L`; its largest window on the schedule
is `nodesWindow … x`. The final stage and the final demand enter as `T(x)`, `P(x)` with
`T, P : PTm 1` programs of the datum.

## Result

`nodes_pole_contradiction`: the finite pole contradiction (`concrete_pole_contradiction` on the
stage family of `nodesGrid g s₀ cap extra T P`), with the hypotheses

(i) the determinant side, at the datum and at the nodes of the largest window:
  * `srcF`, `srcG`: the two source guards of `s₀` at `x`
    (`source (q(x)) (d(x))` for the left and the right modulus and the twist `d`);
  * `unitAtNodes`: `1 ≤ M` at the packed input `(k_i, x)` of every node `i < W`;
  * `scalar : scalarAtNodes …`: the scalar inequality `scalarAtCutoff` (the inequality `T ≤ W + 10·U` of
    `TerminalScalarReduction`, the main inequality of the source proof) at the packed input of every
    node `i < W`;
(ii) the germ inputs (`germs`, `hC₀`, `initial`, `hC`, `hcan`, `germ`), unchanged;
(iii) the quadrature overlap `overlap`, unchanged;
(iv) the pole test (`hP`, `hc`, `witness`), unchanged;
(v) `hu : 1 ≤ u(x)`, `hv : 1 ≤ v(x)`: the shift of `g` is positive at the datum, unchanged;
(0) `substPair`: substitution commutes with `PrimeRemainderPairScale.pairScaleFloor`. This is a
  statement about syntax that mentions none of the data; it is used only to read the cutoff floor
  of the lifted configuration at the packed input of a node (`BlockNodesLift`), and would be
  discharged by substitution lemmas for the defined terms below `pairScaleFloor`.

The cutoff floor `large` and the guard `Q` at the nodes are derived (`BlockNodesGuard.node_guards`),
and `hF` holds by the choice of `F` (`BlockNodesGuard.demand_floor`).

Not proved here: all hypotheses listed in (0)–(v).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockNodesPole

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
open BlockCoverDensity (largestWindow)
open BlockGridChoice (frozenGrid)
open BlockGridPole (chosen_pole_contradiction)
open BlockNodesGuard (blockFloor cofinalGuard demandProgram demand_floor node_guards)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPairScale (pairScaleFloor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)

/-- The grid of the contradiction: `chosenGrid` frozen at its representative, with the demand bound
`demandProgram cap extra T P` and the block floor `blockFloor g s₀`. -/
abbrev nodesGrid (g : Grid) (s₀ : Inputs) (cap : PTm 2) (extra : PTm 3) (T P : PTm 1) : Grid :=
  frozenGrid g s₀ (demandProgram cap extra T P) (blockFloor g s₀)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The largest window of the schedule on the grid of the contradiction. -/
abbrev nodesWindow (g : Grid) (s₀ : Inputs) (cap : PTm 2) (extra : PTm 3) (T P : PTm 1) (x : PTm n) :
    PTm n :=
  largestWindow (nodesGrid g s₀ cap extra T P) cap extra (scalarAt T x) (scalarAt P x) x

/-- **The scalar inequality at the nodes**: `scalarAtCutoff` at the packed input `(k_i, x)` of every
node `i` of the largest window. -/
abbrev scalarAtNodes (g : Grid) (s₀ : Inputs) (M : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (T P : PTm 1) (x : PTm n) : Fm PTm n :=
  guardRows (nodesGrid g s₀ cap extra T P) (scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M)
    (nodesWindow g s₀ cap extra T P x) x

/-- **The staged pole contradiction with the cofinal guards at the nodes.** -/
theorem nodes_pole_contradiction
    -- (0) the substitution lemma of the scale floor of the two source charts (syntax only)
    (substPair : ∀ {k l : ℕ} (σ : Fin k → PTm l) (q m d J b : PTm k),
      Syn.subst σ (pairScaleFloor q m d J b) =
        pairScaleFloor (Syn.subst σ q) (Syn.subst σ m) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ b))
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
    Γ ⊢[PRAAx] φ := by
  have all : [cofinalGuard g s₀ M] ⊢[PRAAx]
      (source (liftInputs s₀).leftModulus (liftInputs s₀).twist ⋏
        source (liftInputs s₀).rightModulus (liftInputs s₀).twist ⋏
        le (PrimeRemainderCofinalPlaces.cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g)))
          NearRowsCofinal.cutoffCoordinate ⋏
        le one M ⋏ scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M) := Prf.hyp0
  exact chosen_pole_contradiction g s₀ (demandProgram cap extra T P) (blockFloor g s₀) M
    (cofinalGuard g s₀ M) phase cap extra G (scalarAt T x) (scalarAt P x) x B φ
    all.andE₁ all.andE₂.andE₁ all.andE₂.andE₂.andE₁ all.andE₂.andE₂.andE₂.andE₁
    all.andE₂.andE₂.andE₂.andE₂
    (node_guards substPair g s₀ (demandProgram cap extra T P) M _ x srcF srcG unitAtNodes scalar)
    hu hv (demand_floor cap extra T P x)
    germs overlap hC₀ initial hC hcan germ hP hc witness

#print axioms nodes_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockNodesPole
