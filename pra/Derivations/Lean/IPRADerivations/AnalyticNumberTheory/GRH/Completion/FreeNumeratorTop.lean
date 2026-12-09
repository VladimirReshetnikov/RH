import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FreeNumeratorGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockNodesJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.InitialGermSelf

/-!
# The normalised joined continuation on the free-numerator grid, with the stage-zero self germ

Notation of `FreeNumeratorGrid`: the base grid `g` carries its own kernel numerator `j`; the free
one-block grid is `freeGrid g s₀ c T P`, its anchored stage family `freeStage`, the normalised weights
`freeNormWeight ν`. This module restates for the free grid the three top theorems of the saturated
chain:

* `OneBlockNodesClocks`: the raised clocks. `freeLogRaise g c T P = windowLogClock g c T P` and
  `freeKernelRaise g c T P = windowKernelClock g c T P (windowBound g)` read the shift, the kernel
  numerator `j` and denominator `w` of `g`, the cap and `T, P`, but neither `logMin` nor the kernel
  clock; `freeKernelGrid` raises the kernel clock of `g` by `freeKernelRaise`, `freeLogInputs` raises
  `logMin(s₀)` by `freeLogRaise`. Then `free_log_clock_paid`, `free_kernel_clock_paid` (the proofs
  of `log_clock_paid`, `kernel_clock_paid` with `saturatedGrid g T` replaced by `g`).
* `NormalisedJoinTop.normalised_join_contradiction` → `free_normalised_contradiction`: the node
  comparison (group (iii)) derived by `OneBlockNodesStage.schedule_nodes`, which is generic in the
  grid: its window guards use `K = j · 2v + 1` (`WindowGuardsPole.windowBound`) and need only
  `u, v, w ≥ 1`, not the saturation.
* `InitialGermJoin.self_germ_join_contradiction` → `free_self_germ_contradiction`: the germ program
  `freeSelfGerm ν g s₀ c T P G'` (the stage-zero germ is the window's own Taylor polynomial), with
  `hC₀` and `initial` discharged; and `free_zero_germ_inputs`, the stage-zero germ inputs from the
  radius-32 cap of that polynomial, the length and the overlap of the stage-one germ.

Each theorem carries, beyond the hypotheses of its saturated counterpart, the non-saturation guard
`room : T(x) · u w ≤ j · 2v` (`kernelRoom g T(x) x`). The kernel numerator `j` is unchanged by the
raises, so `room` is stated on `g`.

Not proved here (explicit hypotheses): in `free_normalised_contradiction` and
`free_self_germ_contradiction`, (i) `srcF`, `srcG`, `unitAtNodes`, `scalar`; (ii) `germs`, `hC`,
`hcan`, `germ` (and `hC₀`, `initial` in `free_normalised_contradiction`); (iv) `hc`, `witness`;
(v) `hu`, `hv`, `hw`, `final`; and `room`. In `free_zero_germ_inputs`: `cap₀`, `hC₁`, `overlap`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorTop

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
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleFamily (stageGrid)
open BlockNodesGuard (demand_floor)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotTransfer (chartOverlap)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackScheduleStage (kernelRoom)
open MomentCapsSchedule (capLength)
open AnchoredChainGrid (anchor_clock_at)
open ContinuationAssembly (contSlack contDemand nextDemand firstDemand)
open OneBlockRows (oneOrder one_block_inputs)
open OneBlockJoinClock (clock_room clock_anchor_room)
open OneBlockJoin (joinBound log_gap)
open WindowGuardsPole (windowLogClock subst_windowLogClock windowKernelClock subst_windowKernelClock
  windowBound subst_windowBound final_large)
open OneBlockNodesStage (schedule_nodes)
open OneBlockNodesHorizon (schedule_horizon)
open InitialGermSelf (selfGerm stageGerm stage_initial stage_length stage_zero_germ_inputs)
open FreeNumeratorGrid (freeInputs freeGrid freeAnchor freeAnchored freeWindowProgram freeArgument freeWindow
  freeNormWeight free_norm_one_block_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The raised clocks -/

/-- The log clock program of the window guards of the free grid, as a program of the datum. -/
def freeLogRaise (g : Grid) (c T P : PTm 1) : PTm 1 := windowLogClock g c T P (var 0)

/-- The kernel clock program of the window guards at `K = windowBound g`, as a program of the datum. -/
def freeKernelRaise (g : Grid) (c T P : PTm 1) : PTm 1 :=
  windowKernelClock g c T P (windowBound g (var 0)) (var 0)

/-- **The grid with the raised kernel clock** `q := q(g) + freeKernelRaise`. -/
def freeKernelGrid (g : Grid) (c T P : PTm 1) : Grid :=
  { g with kernelClock := g.kernelClock+freeKernelRaise g c T P }

/-- **The configuration with the raised log floor** `logMin := logMin(s₀) + freeLogRaise`. -/
def freeLogInputs (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Inputs :=
  { s₀ with logMin := s₀.logMin+freeLogRaise g c T P }

theorem free_log_raise_at (g : Grid) (c T P : PTm 1) (x : PTm n) :
    scalarAt (freeLogRaise g c T P) x = windowLogClock g c (scalarAt T x) (scalarAt P x) x := by
  simp only [freeLogRaise, scalarAt, subst_windowLogClock, Syn.subst_var]

theorem free_kernel_raise_at (g : Grid) (c T P : PTm 1) (x : PTm n) :
    scalarAt (freeKernelRaise g c T P) x =
      windowKernelClock g c (scalarAt T x) (scalarAt P x) (windowBound g x) x := by
  simp only [freeKernelRaise, scalarAt, subst_windowKernelClock, subst_windowBound, Syn.subst_var]

/-- **The log clock pays the window programs** on the anchored grid of the raised configuration. -/
theorem free_log_clock_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (windowLogClock (freeAnchored (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) c
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt (freeAnchored (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P).logClock x)
        (scalarAt (freeAnchored (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P).gridClock x)) := by
  have gap := log_gap (Γ := Γ) (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P)
    (joinBound (freeKernelGrid g c T P) c T P) x
  have hm : scalarAt (freeLogInputs g s₀ c T P).logMin x =
      scalarAt s₀.logMin x+windowLogClock g c (scalarAt T x) (scalarAt P x) x := by
    show scalarAt (s₀.logMin+freeLogRaise g c T P) x = _
    rw [← free_log_raise_at g c T P x]
    simp only [scalarAt, PTm.subst_add]
  rw [hm] at gap
  rw [anchor_clock_at]
  show Γ ⊢[PRAAx] le (windowLogClock g c (scalarAt T x) (scalarAt P x) x) _
  exact le_trans (le_trans (le_add_left (windowLogClock g c (scalarAt T x) (scalarAt P x) x) (scalarAt s₀.logMin x))
    (le_succ_self _)) gap

/-- **The kernel clock pays the window programs** on the anchored grid of the raised grid. -/
theorem free_kernel_clock_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (windowKernelClock (freeAnchored (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) c
        (scalarAt T x) (scalarAt P x) (windowBound (freeAnchored (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) x) x)
      (scalarAt (freeAnchored (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P).kernelClock x) := by
  have hk : scalarAt (freeKernelGrid g c T P).kernelClock x =
      scalarAt g.kernelClock x+windowKernelClock g c (scalarAt T x) (scalarAt P x) (windowBound g x) x := by
    show scalarAt (g.kernelClock+freeKernelRaise g c T P) x = _
    rw [← free_kernel_raise_at g c T P x]
    simp only [scalarAt, PTm.subst_add]
  show Γ ⊢[PRAAx] le (windowKernelClock g c (scalarAt T x) (scalarAt P x) (windowBound g x) x)
    (scalarAt (freeKernelGrid g c T P).kernelClock x)
  rw [hk]
  exact le_add_left _ _

/-! ### The normalised joined continuation with the node inputs discharged -/

/-- **The normalised joined continuation on the free grid.** `NormalisedJoinTop.normalised_join_contradiction`
for the base grid `g` (kernel numerator `j` kept), with the non-saturation `room` as a hypothesis. -/
theorem free_normalised_contradiction (ν : PTm 1) (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G : PTm 3) (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (freeGrid (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) (le one M)
      (freeWindow (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (freeGrid (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (freeInputs (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P))
        (lift (oneOrder (freeKernelGrid g c T P) (joinBound (freeKernelGrid g c T P) c T P))) M)
      (freeWindow (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P x) x)
    -- (ii) the germs (of the normalised quadrature)
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs G (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (freeNormWeight ν (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
        (freeArgument (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (freeWindowProgram (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) zero (firstDemand g c T P x) x)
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
      (inst3 (freeWindowProgram (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (freeNormWeight ν (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
          (freeArgument (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P))
        (inst3 (freeWindowProgram (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    -- the non-saturation
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x) :
    Γ ⊢[PRAAx] φ := by
  have inputs := one_block_inputs (freeKernelGrid g c T P) (freeInputs (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
    (joinBound (freeKernelGrid g c T P) c T P) M x srcF srcG unitAtNodes scalar hv
  have ready : Γ ⊢[PRAAx] sourceReady (freeGrid (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) x :=
    inputs.andE₁
  have hF := demand_floor (Γ := Γ) (constantCap c) (contSlack (freeKernelGrid g c T P) c) T P x
  have horizon := schedule_horizon (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P)
    (joinBound (freeKernelGrid g c T P) c T P) (constantCap c)
    (taylorSlack (constantCap c) (stageGrid (freeAnchored (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P))
      (capLength c))
    (scalarAt T x) (scalarAt P x) x hF
  have both := schedule_nodes (freeGrid (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
    (freeAnchor (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) c (scalarAt T x) (scalarAt P x) x ready
    (clock_room (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) (joinBound (freeKernelGrid g c T P) c T P) x)
    (clock_anchor_room (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) (joinBound (freeKernelGrid g c T P) c T P) x)
    hu hv hw (final_large g c (scalarAt P x) x final) horizon
    (free_log_clock_paid g s₀ c T P x) (free_kernel_clock_paid g s₀ c T P x)
  exact free_norm_one_block_contradiction ν (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) M c T P phase G x B φ
    srcF srcG unitAtNodes scalar germs hC₀ initial hC hcan germ
    (.allI (.impI (.impI (both.allOpen.wk.wk.impE Prf.hyp1).andE₂)))
    (.allI (.impI (both.allOpen.wk.impE Prf.hyp0).andE₁))
    hc witness hu hv final room

/-! ### The stage-zero self germ -/

/-- The stage-zero self germ of the normalised free quadrature, in the variables `(demand, datum)`. -/
abbrev freeSelf (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  selfGerm (freeNormWeight ν (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
    (freeArgument (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
    (freeWindowProgram (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)

/-- **The germ program**: the self germ at the stage zero, `G'` at the stages `t ≥ 1`. -/
abbrev freeSelfGerm (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G' : PTm 3) : PTm 3 :=
  stageGerm (freeSelf ν g s₀ c T P) G'

/-- **The normalised free continuation with the stage-zero self germ.** `free_normalised_contradiction`
for `G = freeSelfGerm ν g s₀ c T P G'`, with `hC₀` and `initial` discharged. -/
theorem free_self_germ_contradiction (ν : PTm 1) (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G' : PTm 3) (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (freeGrid (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) (le one M)
      (freeWindow (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (freeGrid (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (freeInputs (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P))
        (lift (oneOrder (freeKernelGrid g c T P) (joinBound (freeKernelGrid g c T P) c T P))) M)
      (freeWindow (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P x) x)
    -- (ii) the germs (of the normalised quadrature)
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs (freeSelfGerm ν g s₀ c T P G') (constantCap c) (contDemand g c) (var 0)
        (nextDemand g c T P x) (Syn.shift x)))
    (hC : Γ ⊢[PRAAx] length (inst3 (freeSelfGerm ν g s₀ c T P G') (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 (freeSelfGerm ν g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 (freeSelfGerm ν g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (num 4) one B one)
    -- (iv) the pole test (on the normalised quadrature)
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (freeWindowProgram (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (freeNormWeight ν (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
          (freeArgument (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P))
        (inst3 (freeWindowProgram (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    -- the non-saturation
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x) :
    Γ ⊢[PRAAx] φ :=
  free_normalised_contradiction ν g s₀ M c T P phase (freeSelfGerm ν g s₀ c T P G') x B φ
    srcF srcG unitAtNodes scalar germs
    (stage_length _ _ _ G' (firstDemand g c T P x) x)
    (stage_initial _ _ _ G' (firstDemand g c T P x) x)
    hC hcan germ hc witness hu hv hw final room

/-- **The stage-zero germ inputs** of `freeSelfGerm ν g s₀ c T P G'` at a demand `k` of the stage one,
from the radius-32 cap of `F_p`, `p = contDemand(0, k, x)`, the length of `G'(1,k,x)` and its
overlap with `F_p`. -/
theorem free_zero_germ_inputs (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G' : PTm 3) (k x : PTm n)
    (cap₀ : Γ ⊢[PRAAx] diskCap
      (buffer (freeNormWeight ν (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
        (freeArgument (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero k x) x)
        (inst3 (freeWindowProgram (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) zero
          (ap3 (contDemand g c) zero k x) x)
        (pairT zero x)) (num 32) one (inst2 (constantCap c) zero x) one)
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) k x) ≐ succ (inst3 degreeProgram (succ zero) k x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) k x)
      (buffer (freeNormWeight ν (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
        (freeArgument (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero k x) x)
        (inst3 (freeWindowProgram (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) zero
          (ap3 (contDemand g c) zero k x) x)
        (pairT zero x)) (k+two)) :
    Γ ⊢[PRAAx] wideGermInputs (freeSelfGerm ν g s₀ c T P G') (constantCap c) (contDemand g c) zero k x :=
  stage_zero_germ_inputs _ _ _ G' (constantCap c) (contDemand g c) k x cap₀ hC₁ overlap

#print axioms free_log_clock_paid
#print axioms free_kernel_clock_paid
#print axioms free_normalised_contradiction
#print axioms free_self_germ_contradiction
#print axioms free_zero_germ_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorTop
