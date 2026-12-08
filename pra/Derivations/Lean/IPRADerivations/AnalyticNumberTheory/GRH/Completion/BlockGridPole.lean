import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockGridRoom

/-!
# The staged pole contradiction on a grid placed at the start of a scale block

`BlockCoverPole.block_pole_contradiction` derives the finite pole contradiction for the stage family
of a block grid `blockGrid g₀ s₀ n₀` and keeps six arithmetic guards at the base datum `x`:
`ready`, `room`, `cutoffCap`, `low`, `startRoom`, `demandRoom`. This module restates it for the grid
`chosenGrid g s₀ F L` of `BlockGridChoice` and the representative `n₀ = 2 ^ (e M)`, for which all
six guards are derived:

* `low`, `startRoom`: `BlockGridChoice.chosen_low`, `chosen_start_room`, with no hypothesis;
* `cutoffCap`, `demandRoom`: `chosen_cutoff_cap`, `chosen_demand_room`, from `d ≤ D(x)`, where `d` is
  the number of doublings of the largest window of the schedule and `D` the doubling budget of the
  demand bound `F`; this follows from `hF : F₀ ≤ F(x)`, with `F₀` the argument floor of the stage
  zero (`BlockCoverFloor.base_doublings_mono`);
* `room`: `BlockGridRoom.frozen_room`, from `hu : 1 ≤ u(x)` and `d + 1 ≤ M = D(x) + L(x) + 1`;
* `ready`: `BlockGridRoom.frozen_ready`, from `hv : 1 ≤ v(x)` and the positivity of the left modulus
  of `s₀` at `x`. The latter is derived here from the source guard `srcF` and the guard `Q` at the
  first node (`left_modulus_of_guard`), so it is not a hypothesis.

## Result

`chosen_pole_contradiction`: `concrete_pole_contradiction` for the stage family of
`frozenGrid g s₀ F L`, with hypotheses

(i) the scalar inequality and the source guards of the cofinal near bound under `Q`, and `Q` at the
  nodes of the largest window (`srcF`, `srcG`, `large`, `hM`, `scalar`, `guard`), unchanged;
(ii) the germ inputs (`germs`, `hC₀`, `initial`, `hC`, `hcan`, `germ`), unchanged;
(iii) the quadrature overlap `overlap`, unchanged;
(iv) the pole test (`hP`, `hc`, `witness`), unchanged;
(v) in place of the six arithmetic guards: `hu : 1 ≤ u(x)`, `hv : 1 ≤ v(x)` (the shift of `g` is
  positive at the datum) and `hF : F₀ ≤ F(x)` (the demand bound `F` bounds the largest argument
  floor of the schedule).

The block floor `L` is free: the representative `n₀ = 2 ^ (e (D + L + 1))` can be put above any
cutoff floor, e.g. the floor `cutoffWithPlaces` of the guard `large`.

Not proved here: the hypotheses (i)–(iv), and `hu`, `hv`, `hF`. The demand bound `F` must be a
program of the datum `x`; `F₀` depends on the schedule data `T`, `P`, `cap`, `extra`, so `hF` is
a condition relating the schedule to the datum.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockGridPole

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
open BlockCoverDensity (largestWindow)
open BlockCoverFloor (base_doublings_mono scheduleFloor)
open BlockCoverPole (block_pole_contradiction largestDoublings)
open BlockGridChoice
  (blockNumber block_number_at chosenGrid chosen_cutoff_cap chosen_demand_room chosen_low
    chosen_start_room frozenGrid representative)
open BlockGridRoom (frozen_ready frozen_room)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open NearRowsBlockGrid (agree_lift blockOrder lift liftInputs)
open NearRowsCofinal (cutoffCoordinate guardRows scalarAtCutoff)
open NearRowsNodes (subst_integerCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody integerCutoff weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The left modulus is positive at the datum** when the guard `Q` holds at the first node of a
nonempty window: the source guard `srcF` contains `1 ≤ q` at the packed input `(k₀, x)`, and the
lifted modulus reads `q(x)` there. -/
theorem left_modulus_of_guard (g : Grid) (s₀ : Inputs) (Q : Fm PTm 1) (N x : PTm n)
    (srcF : [Q] ⊢[PRAAx] source (liftInputs s₀).leftModulus (liftInputs s₀).twist)
    (guard : Γ ⊢[PRAAx] guardRows g Q N x) (pos : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x) := by
  let k := integerCutoff g zero x
  have row : Γ ⊢[PRAAx] lt zero N ⟶ Q.subst (fun _ => pairT k x) := by
    simpa only [Fm.subst_imp, subst_lt, Fm.subst_subst, subst_pairT, subst_integerCutoff,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using guard.allE zero
  have src : [Q.subst (fun _ => pairT k x)] ⊢[PRAAx]
      (source (liftInputs s₀).leftModulus (liftInputs s₀).twist).subst (fun _ => pairT k x) :=
    srcF.subst _
  have first : [Q.subst (fun _ => pairT k x)] ⊢[PRAAx]
      (le one (liftInputs s₀).leftModulus).subst (fun _ => pairT k x) := src.andE₁
  simp only [subst_le, PTm.subst_succ, PTm.subst_zero] at first
  have opened : Γ ⊢[PRAAx] (Q.subst (fun _ => pairT k x) ⟶
      le one (scalarAt (lift s₀.leftModulus) (pairT k x))) := (Prf.impI first).ofNil
  exact le_congr (.eqRefl _) (agree_lift s₀.leftModulus k x) (opened.impE (row.impE pos))

/-- **The staged pole contradiction on the chosen grid.** `block_pole_contradiction` for
`chosenGrid g s₀ F L` and the representative `n₀ = 2 ^ (e M)`, with the six arithmetic guards
replaced by the positivity of the shift (`hu`, `hv`) and the demand bound `hF : F₀ ≤ F(x)`. -/
theorem chosen_pole_contradiction (g : Grid) (s₀ : Inputs) (F L M : PTm 1) (Q : Fm PTm 1)
    (phase cap : PTm 2) (extra G : PTm 3) (T P x B : PTm n) (φ : Fm PTm n)
    -- (i) the scalar inequality and the source guards
    (srcF : [Q] ⊢[PRAAx] source (liftInputs s₀).leftModulus (liftInputs s₀).twist)
    (srcG : [Q] ⊢[PRAAx] source (liftInputs s₀).rightModulus (liftInputs s₀).twist)
    (large : [Q] ⊢[PRAAx]
      le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g))) cutoffCoordinate)
    (hM : [Q] ⊢[PRAAx] le one M)
    (scalar : [Q] ⊢[PRAAx] scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M)
    (guard : Γ ⊢[PRAAx] guardRows (frozenGrid g s₀ F L) Q
      (largestWindow (frozenGrid g s₀ F L) cap extra T P x) x)
    -- (v) the shift and the demand bound
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hF : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) (scalarAt F x))
    -- (ii) the germ inputs
    (germs : Γ ⊢[PRAAx] onSchedule T
      (germInputs degreeProgram G (capProgram cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    -- (iii) the quadrature overlap
    (overlap : Γ ⊢[PRAAx] onSchedule T
      (quadratureOverlap (stageGrid (frozenGrid g s₀ F L)) (windowProgram (stageGrid (frozenGrid g s₀ F L)) cap)
        degreeProgram (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    -- (ii) the germ inputs at the stages zero and `T`
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid (frozenGrid g s₀ F L))) (argumentBody (stageGrid (frozenGrid g s₀ F L)))
        (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram (stageGrid (frozenGrid g s₀ F L)) cap) zero (horizon (demand cap extra) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x) (horizon (demand cap extra) T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    -- (iv) the pole test
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (stageGrid (frozenGrid g s₀ F L)) cap) T P x)
      (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid (frozenGrid g s₀ F L)))
          (argumentBody (stageGrid (frozenGrid g s₀ F L))))
        (inst3 (windowProgram (stageGrid (frozenGrid g s₀ F L)) cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have hd : Γ ⊢[PRAAx] le (largestDoublings (chosenGrid g s₀ F L) s₀ (representative g F L) cap extra T P x)
      (baseDoublings g (scalarAt F x) x) :=
    base_doublings_mono (frozenGrid g s₀ F L) _ _ x hF
  have below : Γ ⊢[PRAAx]
      le (succ (largestDoublings (chosenGrid g s₀ F L) s₀ (representative g F L) cap extra T P x))
        (scalarAt (blockNumber g F L) x) := by
    rw [block_number_at]
    exact Order.succ_le_succ (le_trans hd (le_add_right _ _))
  have window : Γ ⊢[PRAAx] lt zero (largestWindow (frozenGrid g s₀ F L) cap extra T P x) :=
    Common.one_le_mul _ _ (pw_one_le Common.one_le_two _) (pw_one_le Common.one_le_two _)
  have hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x) :=
    left_modulus_of_guard (frozenGrid g s₀ F L) s₀ Q _ x srcF guard window
  exact block_pole_contradiction (chosenGrid g s₀ F L) s₀ (representative g F L) M Q phase cap extra G
    T P x B φ srcF srcG large hM scalar guard
    (frozen_ready g s₀ F L x hq hv)
    (frozen_room g s₀ F L _ x hu below)
    (chosen_cutoff_cap g s₀ F L _ x hd)
    (chosen_low g s₀ F L x)
    (chosen_start_room g s₀ F L x)
    (chosen_demand_room g s₀ F L _ x hd)
    germs overlap hC₀ initial hC hcan germ hP hc witness

#print axioms left_modulus_of_guard
#print axioms chosen_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockGridPole
