import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockJoinClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockJoinWindows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitChainPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContinuationAssembly

/-!
# The anchored continuation on the one-block grid

`SplitChainPole.anchored_pole_contradiction` is the finite pole contradiction of the continuation for
the quadrature anchored at `2^r b`: density and Jacobian of the stage family `stageGrid G` of a base
grid `G`, kernels and Taylor arguments measured from the anchor. `OneBlockRows.one_block_inputs`
proves the near rows of the one-block grid on its whole window `W = 2^D · n₀ · b`. Here the two are
joined.

## The grid (programs of the datum)

The data are a grid `g`, a configuration `s₀`, and programs `M, c, T, P` (scalar program, constant
cap, final stage, final demand). With the slack `contSlack g c` and the demand
`contDemand g c = demand (constantCap c) (contSlack g c)` of `ContinuationAssembly`:

* the demand bound `F = joinBound g c T P`: the argument floor of the stage zero of the schedule
  (`BlockNodesGuard.demandProgram`), so `F₀ ≤ F(x)` by reflexivity;
* `g' = saturatedGrid g T`: `g` with the kernel numerator `T u w` (non-saturation over `T` stages);
* the configuration `joinInputs = clockInputs g' s₀ F`: `s₀` with `logMin` raised by `c_g + e M`
  (`OneBlockJoinClock`), so that the log clock pays the anchor;
* the base grid `G₀ = joinGrid g s₀ c T P = oneFrozen g' joinInputs F` (near order `⌊D/214⌋`, first
  node `n₀ = 2^(eM)`, window `W`), and the anchor exponent `r = joinAnchor = eM - 1`, so that the
  anchor `2^r b = b n₀ / 2` lies one doubling below the first node `b (n₀ - 1)`.

The slack and the demand read only the shift `u/v`, which all these grids keep, so the demand of the
anchored theorem on `G₀` is `contDemand g c` (by `rfl`).

## Result

`one_block_contradiction`: every formula `φ` from the hypotheses below. Write `R = joinAnchor`,
`g'' = anchorGrid G₀ R` (the anchored grid), `N_t` the anchored window of the stage `t`
(`joinWindowProgram`), `k_t = nextDemand`, `s_t = nodePrecision (capLength c) k_t d'_t x`,
`R_t = taylorRadius`.

(i) The determinant side (the near rows on the one-block window `W`):
  * `srcF`, `srcG`: the source guards of the left and the right modulus of `s₀` at `x`;
  * `unitAtNodes`: `1 ≤ M` at the packed input `(k_i, x)` of every node `i < W`;
  * `scalar`: the scalar inequality `T ≤ W + 10 U` (`scalarAtCutoff`) of the configuration
    `joinInputs` at the order `⌊D/214⌋ + 1` at the packed input of every node `i < W`.

(ii) The germs: `germs` on the schedule, `hC₀`, `initial` (stage zero, anchored weights and
  arguments), `hC`, `hcan`, `germ` (stage `T(x)`).

(iii) The node comparison at the anchor: `nodes` (`windowLog g'' N_(t+1) t d_t (s_t+1) x` under the
  non-saturation and the stage observation) and `logGuards` (`logGuard g'' N_(t+1) R_t (s_t+1) x`).

(iv) The pole test: `hc`, `witness`.

(v) The guards that remain: `hu : 1 ≤ u(x)`, `hv : 1 ≤ v(x)` and
  `final : 5 (52 + 4 lengthSum(c(x)) + slackOffset) ≤ P(x)`.

Discharged here: the density inputs on the schedule and at the stage `T(x)` (from (i), `hv`, the
window inclusion `OneBlockJoinClock.anchored_window_top` and `OneBlockJoinWindows`); the grid guards
on the schedule (`gridRoom`, from `OneBlockRoom.one_room`); `anchorRoom` (`clock_anchor_room`);
`clockRoom` (`clock_room`, by the choice of `joinInputs`); the non-saturation `T u w ≤ j · 2v`
(`join_saturation`, by the choice of `g'`).

## Feasibility of the remaining guards

The three guards of (v) are not refutable on this grid: `hu`, `hv` are positivity conditions on the
shift of `g` (a free choice), and `final` is a lower bound on the free program `P` by programs that
do not read `P`. In particular, unlike `ContinuationAssembly.continuation_contradiction` (whose offset
guard `o ≤ b` is false, `ContinuationAssembly.offset_room_false`), no guard of this theorem is known
to be false. The log clock of the grid exceeds the clock of the anchor by at least `logMin(s₀) + 1`
(`log_gap`), with `logMin(s₀)` free, so the last conjunct of `logGuard` (iii),
`3^(R_t+1) · 8u · 2^(s_t+2) ≤ 2^(p ∸ (c+r)) · 2v`, can be met by the choice of `s₀`.

Not proved here: all hypotheses listed in (i)–(v) are explicit arguments.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open BlockCoverDensity (schedule_guards)
open BlockNodesGuard (demandProgram demand_floor)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength)
open KernelExpLog (logGuard windowLog)
open AnchoredChainGrid (anchorGrid clockRoom anchoredStage anchoredWeightBody anchoredArgumentBody)
open SplitChainPole (anchored_pole_contradiction)
open ContinuationAssembly (saturatedGrid contSlack contDemand nextDemand firstDemand)
open OneBlockChoice (oneFloor oneWindow orderGrid)
open OneBlockRows (oneOrder one_block_inputs)
open OneBlockJoinClock (clockInputs clockGrid clockAnchor clock_room clock_anchor_room anchored_window_top
  first_window_top clock_grid_room exponent_block_positive log_min_le)
open OneBlockJoinWindows (anchored_schedule_density anchored_final_density)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The grid -/

/-- The demand bound: the argument floor of the stage zero of the schedule. -/
abbrev joinBound (g : Grid) (c T P : PTm 1) : PTm 1 := demandProgram (constantCap c) (contSlack g c) T P

/-- The configuration with the raised log clock. -/
abbrev joinInputs (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Inputs :=
  clockInputs (saturatedGrid g T) s₀ (joinBound g c T P)

/-- **The base grid**: the one-block grid of the saturated grid. -/
abbrev joinGrid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  clockGrid (saturatedGrid g T) s₀ (joinBound g c T P)

/-- **The anchor exponent** `e M - 1`. -/
abbrev joinAnchor (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 :=
  clockAnchor (saturatedGrid g T) s₀ (joinBound g c T P)

/-- The anchored grid. -/
abbrev joinAnchored (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  anchorGrid (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P)

/-- The anchored stage family. -/
abbrev joinStage (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  anchoredStage (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P)

/-- The window program of the anchored stage family. -/
abbrev joinWindowProgram (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 3 :=
  windowProgram (joinStage g s₀ c T P) (constantCap c)

/-- The weight body of the anchored quadrature. -/
abbrev joinWeight (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  anchoredWeightBody (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P)

/-- The argument body of the anchored quadrature. -/
abbrev joinArgument (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  anchoredArgumentBody (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P)

/-- The one-block window `2^D · n₀ · b` (the nodes of the determinant side). -/
abbrev joinWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  oneWindow (saturatedGrid g T) (joinInputs g s₀ c T P) (joinBound g c T P) x

/-- The slack of the stage family of the base grid is `contSlack g c`. -/
theorem join_slack_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) :
    taylorSlack (constantCap c) (stageGrid (joinGrid g s₀ c T P)) (capLength c) = contSlack g c := rfl

/-! ### The arithmetic guards fixed by the grid -/

/-- **The kernel is not saturated** on the `T(x)` stages. -/
theorem join_saturation (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] kernelRoom (joinGrid g s₀ c T P) (scalarAt T x) x := by
  have e : scalarAt (T*(g.shiftNumerator*g.kernelDenominator)) x =
      scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x) := by
    simp only [scalarAt, PTm.subst_mul]
  show Γ ⊢[PRAAx] le (scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))
    (scalarAt (T*(g.shiftNumerator*g.kernelDenominator)) x*(two*scalarAt g.shiftDenominator x))
  rw [e]
  ipra_le 𝔞 (scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))*(2*sl hv+1)

/-- **The log clock exceeds the clock of the anchor by more than `logMin(s₀)`**:
`logMin(s₀) + 1 ≤ p ∸ (c + r)`. -/
theorem log_gap (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (succ (scalarAt s₀.logMin x))
      (monus (scalarAt (clockGrid g s₀ F).logClock x)
        (scalarAt (clockGrid g s₀ F).gridClock x+scalarAt (clockAnchor g s₀ F) x)) := by
  let s₁ := clockInputs g s₀ F
  let g₁ := orderGrid g F
  let L₁ := oneFloor g s₁ F
  let p := scalarAt (BlockGridChoice.frozenLog g₁ s₁ F L₁) x
  let cg := scalarAt g₁.gridClock x
  let E := scalarAt (BlockGridChoice.scaleExponent g₁) x*scalarAt (BlockGridChoice.blockNumber g₁ F L₁) x
  let m := scalarAt s₀.logMin x
  show Γ ⊢[PRAAx] le (succ m)
    (monus p (scalarAt (BlockGridChoice.chosenClock g₁ s₁ F L₁) x+scalarAt (AnchoredChainFrozen.frozenAnchor g₁ F L₁) x))
  rw [BlockGridRoom.clock_at, AnchoredChainFrozen.frozen_anchor_at]
  have log : Γ ⊢[PRAAx] le (scalarAt (s₀.logMin+(g₁.gridClock+BlockGridChoice.scaleExponent g₁*
      BlockGridChoice.blockNumber g₁ F L₁)) x) p :=
    log_min_le (PrimeRemainderCofinalNearScale.atNear s₁ (BlockGridChoice.representative g₁ F L₁)
      (succ g₁.nearOrder)) s₁.leftModulus x
  have hY : scalarAt (s₀.logMin+(g₁.gridClock+BlockGridChoice.scaleExponent g₁*
      BlockGridChoice.blockNumber g₁ F L₁)) x = m+(cg+E) := by
    simp only [m, cg, E, scalarAt, PTm.subst_add, PTm.subst_mul]
  have key : Γ ⊢[PRAAx] le (m+(cg+E)) p := by
    rw [hY] at log
    exact log
  have hcp : Γ ⊢[PRAAx] le cg p := le_trans (le_trans (le_add_right cg E) (le_add_left _ m)) key
  have hc : Γ ⊢[PRAAx] monus p (monus p cg) ≐ cg := Common.monus_monus_of_le hcp
  have hE1 : Γ ⊢[PRAAx] le one E := exponent_block_positive g₁ F L₁ x
  have hE : Γ ⊢[PRAAx] E ≐ succ (pred E) := (ActualScheduleWindow.succ_pred hE1).eqSymm
  have re : Γ ⊢[PRAAx] m+(cg+E) ≐ succ m+(cg+pred E) :=
    (congrAdd (.eqRefl m) (congrAdd (.eqRefl cg) hE)).eqTrans (by ipra_ring)
  have gap : Γ ⊢[PRAAx] le (succ m) (monus p (cg+pred E)) :=
    SlackScheduleProgram.le_monus_of_add_le (le_congr re (.eqRefl _) key)
  exact le_congr (.eqRefl _) (congrMonus (.eqRefl p) (congrAdd hc.eqSymm (.eqRefl _))) gap

/-! ### The anchored continuation on the one-block grid -/

/-- **The anchored continuation on the one-block grid.** The pole contradiction of the anchored
quadrature on `joinGrid`, with the density inputs, the grid guards, `anchorRoom`, `clockRoom` and the
non-saturation supplied by the one-block near rows and the choice of the grid. Hypotheses: (i)
determinant side, (ii) germs, (iii) node comparison at the anchor, (iv) pole test, (v) remaining
guards; see the module documentation. -/
theorem one_block_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2) (G : PTm 3)
    (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P) (le one M) (joinWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P)
      (scalarAtCutoff (liftInputs (joinInputs g s₀ c T P)) (lift (oneOrder (saturatedGrid g T) (joinBound g c T P))) M)
      (joinWindow g s₀ c T P x) x)
    -- (ii) the germs
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs G (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (joinWeight g s₀ c T P) (joinArgument g s₀ c T P)
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (joinWindowProgram g s₀ c T P) zero (firstDemand g c T P x) x)
        (pairT zero x))
      (inst3 G zero (firstDemand g c T P x) x) (firstDemand g c T P x))
    (hC : Γ ⊢[PRAAx] length (inst3 G (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G (scalarAt T x) (scalarAt P x) x) (num 4) one B one)
    -- (iii) the node comparison at the anchor
    (nodes : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (kernelUnsaturated (joinGrid g s₀ c T P) (var 0) (Syn.shift x) ⟶
        stageObservation (joinWeight g s₀ c T P) (joinArgument g s₀ c T P) (joinWindowProgram g s₀ c T P)
          degreeProgram G (var 0) (ap3 (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x) ⟶
        windowLog (joinAnchored g s₀ c T P)
          (inst3 (joinWindowProgram g s₀ c T P) (succ (var 0)) (nextDemand g c T P x) (Syn.shift x))
          (var 0)
          (inst3 degreeProgram (var 0) (ap3 (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x))
            (Syn.shift x))
          (succ (nodePrecision (capLength c) (nextDemand g c T P x)
            (inst3 degreeProgram (succ (var 0)) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x)))
          (Syn.shift x)))
    (logGuards : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (logGuard (joinAnchored g s₀ c T P)
        (inst3 (joinWindowProgram g s₀ c T P) (succ (var 0)) (nextDemand g c T P x) (Syn.shift x))
        (taylorRadius (constantCap c) (joinStage g s₀ c T P) (var 0) (nextDemand g c T P x) (Syn.shift x))
        (succ (nodePrecision (capLength c) (nextDemand g c T P x)
          (inst3 degreeProgram (succ (var 0)) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x)))
        (Syn.shift x)))
    -- (iv) the pole test
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (joinWindowProgram g s₀ c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (joinWeight g s₀ c T P) (joinArgument g s₀ c T P))
        (inst3 (joinWindowProgram g s₀ c T P) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x)) :
    Γ ⊢[PRAAx] φ := by
  have inputs := one_block_inputs (saturatedGrid g T) (joinInputs g s₀ c T P) (joinBound g c T P) M x
    srcF srcG unitAtNodes scalar hv
  have ready : Γ ⊢[PRAAx] PrimeRemainderDyadicLaplaceQuadrature.sourceReady (joinGrid g s₀ c T P) x :=
    inputs.andE₁
  have rowsW : Γ ⊢[PRAAx] PrimeRemainderDyadicLaplaceQuadrature.nearRows (joinGrid g s₀ c T P)
      (joinWindow g s₀ c T P x) x := inputs.andE₂.andE₁
  have hF : Γ ⊢[PRAAx] le (BlockCoverFloor.scheduleFloor (constantCap c) (contSlack g c) (scalarAt T x)
      (scalarAt P x) zero x) (scalarAt (joinBound g c T P) x) := demand_floor _ _ T P x
  have rowsA : Γ ⊢[PRAAx] PrimeRemainderDyadicLaplaceQuadrature.nearRows (joinGrid g s₀ c T P)
      (ActualScheduleWindow.windowAt (joinStage g s₀ c T P) (scalarAt (joinBound g c T P) x) x) x :=
    ActualLaplaceFloor.near_prefix _ _ _ x
      (anchored_window_top (saturatedGrid g T) s₀ (joinBound g c T P) _ x (le_refl _)) rowsW
  have density := anchored_schedule_density (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P) (constantCap c)
    (contSlack g c) (scalarAt T x) (scalarAt P x) x _ ready rowsA hF
  have last := anchored_final_density (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P) (constantCap c)
    (contSlack g c) (scalarAt T x) (scalarAt P x) x _ ready rowsA hF
  have rowsL : Γ ⊢[PRAAx] PrimeRemainderDyadicLaplaceQuadrature.nearRows (joinGrid g s₀ c T P)
      (BlockCoverDensity.largestWindow (joinGrid g s₀ c T P) (constantCap c) (contSlack g c) (scalarAt T x)
        (scalarAt P x) x) x :=
    ActualLaplaceFloor.near_prefix _ _ _ x (first_window_top (saturatedGrid g T) s₀ (joinBound g c T P) _ x hF)
      rowsW
  have guards := schedule_guards (joinGrid g s₀ c T P) (constantCap c) (contSlack g c) (scalarAt T x)
    (scalarAt P x) x ready rowsL (clock_grid_room (saturatedGrid g T) s₀ (joinBound g c T P) _ x hu hF)
  have main := anchored_pole_contradiction (Γ := Γ) (joinGrid g s₀ c T P) (joinAnchor g s₀ c T P) phase c G
    (scalarAt T x) (scalarAt P x) x B φ
  rw [join_slack_eq] at main
  exact main density germs guards nodes logGuards
    (clock_anchor_room (saturatedGrid g T) s₀ (joinBound g c T P) x)
    (clock_room (saturatedGrid g T) s₀ (joinBound g c T P) x)
    (join_saturation g s₀ c T P x hv) hC₀ initial last.andE₁ last.andE₂ hC hcan germ final hc witness

#print axioms join_saturation
#print axioms log_gap
#print axioms one_block_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockJoin
