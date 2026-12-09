import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowGuardsHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowGuardsClock

/-!
# The window guards of the stage family discharged by two clock programs

Notation as in `WindowLogPole`: `D` the demand program of the slack schedule
(`demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))`), `k_t` the
demand of the stage `t+1`, `H₀ = horizon D T P 0 x` the demand of the stage `0`, `R_t` the Taylor
radius, `s_t` the node precision, `d_t` the order of the stage `t`, `c₀ = shiftCeil (stageGrid g₀) x`,
`ℓ = capAt (capLength c) x`; at the base datum `x`: the shift `u₀/v₀`, the kernel numerator `j₀`,
the kernel denominator `w₀`, the kernel clock `q`, the log clock `p` and the grid clock `v`.

The programs (of the final stage `T`, the final demand `P`, the bound `K` and the datum `x`):

  `topRadius = H₀ + 2c₀`                       (`R_t ≤ topRadius` for `t < T`),
  `topPrecision = 2H₀ + ℓ + 4`                 (`s_t ≤ topPrecision`),
  `windowLogClock = 2(topRadius + 2) + u₀ + (topPrecision + 1) + 7`,
  `windowKernelClock = 3(K+1)(topRadius + 2) + u₀ + (topPrecision + 1) + 7`.

Proved here, as object derivations for free terms:

* `stage_window_guards`: for `t < T`, from `u₀, v₀, w₀ ≥ 1`, `j₀·2v₀ + u₀w₀ ≤ K·u₀w₀`, `P ≥ 45`,
  `windowLogClock ≤ p ∸ v` and `windowKernelClock ≤ q`, the three window guards of the stage `t`
  (`nodeGuard`, `logClockGuard`, `kernelGuard` at `U_t = R_t + 1`, precision `s_t + 1`, order `d_t`).
  The order guard is `WindowGuardsHorizon.order_guard` (`k_t ≥ P ≥ 45`); the clock guards are
  `WindowGuardsClock.log_clock_guard`, `kernel_clock_guard` with the bounds of `WindowGuardsHorizon`
  (`R_t ≤ H₀ + 2c₀`, `s_t ≤ 2H₀ + ℓ + 4`), which hold on the whole schedule because the backward
  demands are nondecreasing towards the stage `0`;
* `window_guards_pole_contradiction`: `WindowLogPole.window_stage_pole_contradiction` with the
  hypothesis `windowGuards` discharged. `u₀ ≥ 1` is read from `guards`, `v₀ ≥ 1` from `logGuards`,
  `P ≥ 45` from `final` (`P ≥ 5·52`);
* `window_bound_pole_contradiction`: the same with `K = j₀·2v₀ + 1` (`windowBound`), for which
  `j₀·2v₀ + u₀w₀ ≤ K·u₀w₀` follows from `u₀w₀ ≥ 1`.

Not proved here (the complete list of hypotheses of `window_guards_pole_contradiction`): those of
`KernelExpPole.representative_stage_pole_contradiction` other than `nodes` (on the schedule
`density`, `germs`, `guards`, `logGuards`; `offset`, `saturation`, `hC₀`, `initial`, `hs`, `hn`,
`hC`, `hcan`, `germ`, `final`, `hc`, `witness`), and four guards on the base datum:

  `hw`:          `1 ≤ w₀`;
  `hK`:          `j₀·2v₀ + u₀w₀ ≤ K·u₀w₀`         (absent in `window_bound_pole_contradiction`);
  `logClock`:    `windowLogClock g₀ c T P x ≤ p ∸ v`;
  `kernelClock`: `windowKernelClock g₀ c T P K x ≤ q`.

The last two are lower bounds on the log and kernel clocks of the base grid by programs of
`(T, P, K, x)`; they are satisfiable by choosing those clocks, but the log clock is not otherwise free:
`sourceReady` (`hs`) fixes the mesh of the source to `mesh(p)`, and `logGuards` asks
`meshScale(p, v) (N_M + b) ≤ H` of the source horizon `H`, so raising `p` raises the source horizon
that the density inputs must cover. No other hypothesis states an inequality on the kernel clock `q`;
it enters the remaining hypotheses only through the sampled kernel in the weights
(`PrimeRemainderDyadicLaplaceQuadrature.weight`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowGuardsPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon subst_horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (positive_product)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody sourceReady nearRows weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards)
open ActualScheduleFamily (stageGrid atDatum at_stage)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt subst_capAt lengthSum)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision shiftCeil subst_shiftCeil)
open SlackScheduleStage (kernelRoom)
open MomentCapsSchedule (capLength)
open NodeArgumentsHarmonic (offsetRoom)
open KernelExpWeights (stepNumerator stepShift)
open KernelExpLog (logGuard)
open WindowLogNode (nodeGuard logClockGuard kernelGuard)
open WindowLogPole (window_stage_pole_contradiction)
open WindowGuardsHorizon (horizon_le_top horizon_ge_final radius_le_top precision_le_top order_guard)
open WindowGuardsClock (log_clock_guard kernel_clock_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The programs -/

/-- `H₀ + 2c₀`: a bound of the Taylor radius `R_t` of every stage `t < T`. -/
def topRadius (g₀ : Grid) (c : PTm 1) (T P x : PTm n) : PTm n :=
  horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x+
    two*shiftCeil (stageGrid g₀) x
ipra_subst topRadius [subst_horizon, subst_shiftCeil]

/-- `2H₀ + ℓ + 4`: a bound of the node precision `s_t` of every stage `t < T`. -/
def topPrecision (g₀ : Grid) (c : PTm 1) (T P x : PTm n) : PTm n :=
  two*horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x+
    capAt (capLength c) x+num 4
ipra_subst topPrecision [subst_horizon, subst_capAt]

/-- The log clock program: `2(topRadius + 2) + u₀ + (topPrecision + 1) + 7`. -/
def windowLogClock (g₀ : Grid) (c : PTm 1) (T P x : PTm n) : PTm n :=
  two*(topRadius g₀ c T P x+one+one)+scalarAt g₀.shiftNumerator x+(topPrecision g₀ c T P x+one)+num 7
ipra_subst windowLogClock [subst_topRadius, subst_topPrecision, subst_scalarAt]

/-- The kernel clock program: `3(K+1)(topRadius + 2) + u₀ + (topPrecision + 1) + 7`. -/
def windowKernelClock (g₀ : Grid) (c : PTm 1) (T P K x : PTm n) : PTm n :=
  num 3*(K+one)*(topRadius g₀ c T P x+one+one)+scalarAt g₀.shiftNumerator x+(topPrecision g₀ c T P x+one)+num 7
ipra_subst windowKernelClock [subst_topRadius, subst_topPrecision, subst_scalarAt]

/-- The bound `K = j₀·2v₀ + 1` of the kernel numerators. -/
def windowBound (g₀ : Grid) (x : PTm n) : PTm n :=
  scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x)+one
ipra_subst windowBound [subst_scalarAt]

/-! ### One stage -/

/-- The three window guards of the stage `t < T`. -/
theorem stage_window_guards (g₀ : Grid) (c : PTm 1) (t T P x K : PTm n)
    (ht : Γ ⊢[PRAAx] lt t T)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g₀.kernelDenominator x))
    (hK : Γ ⊢[PRAAx] le (scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x)+
        scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x)
      (K*(scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x)))
    (hP : Γ ⊢[PRAAx] le (num 45) P)
    (logClock : Γ ⊢[PRAAx] le (windowLogClock g₀ c T P x) (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x)))
    (kernelClock : Γ ⊢[PRAAx] le (windowKernelClock g₀ c T P K x) (scalarAt g₀.kernelClock x)) :
    Γ ⊢[PRAAx]
      nodeGuard g₀ t
          (taylorRadius (constantCap c) (stageGrid g₀) t (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x+one)
          K
          (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x)
            (inst3 degreeProgram (succ t) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x)
            x))
          (inst3 degreeProgram t (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) t (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x) x)
          x ⋏
        logClockGuard g₀
          (taylorRadius (constantCap c) (stageGrid g₀) t (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x+one)
          (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x)
            (inst3 degreeProgram (succ t) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x)
            x))
          x ⋏
        kernelGuard g₀
          (taylorRadius (constantCap c) (stageGrid g₀) t (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x+one)
          K
          (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x)
            (inst3 degreeProgram (succ t) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x)
            x))
          x := by
  have hk := le_trans hP (horizon_ge_final (Γ := Γ) (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c)) T P (succ t) x)
  have hR := radius_le_top (Γ := Γ) (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c)) (stageGrid g₀) t T P x ht
  have hkH := horizon_le_top (Γ := Γ) (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c)) T P (succ t) x
  have hs := precision_le_top (Γ := Γ) (capLength c) t _ _ x hkH
  have hU : Γ ⊢[PRAAx] le (taylorRadius (constantCap c) (stageGrid g₀) t (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x+one)
      (topRadius g₀ c T P x+one) := add_le_add_right one hR
  have hS : Γ ⊢[PRAAx] le (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x)
        (inst3 degreeProgram (succ t) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x) x))
      (topPrecision g₀ c T P x+one) := by
    unfold topPrecision
    ipra_le sl hs
  have hJ : Γ ⊢[PRAAx] le (stepNumerator g₀ t x+stepShift g₀ x) (K*stepShift g₀ x) := by
    unfold stepNumerator stepShift
    exact le_trans (add_le_add_right _ (Common.monus_le_self _ _)) hK
  have node : Γ ⊢[PRAAx] nodeGuard g₀ t
      (taylorRadius (constantCap c) (stageGrid g₀) t (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x+one)
      K
      (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x)
        (inst3 degreeProgram (succ t) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x)
        x))
      (inst3 degreeProgram t (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) t (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P (succ t) x) x) x)
      x := by
    unfold nodeGuard
    exact .andI hu (.andI hv (.andI hw (.andI hJ (order_guard (constantCap c) (stageGrid g₀) (capLength c) t _ x hk))))
  exact .andI node (.andI (log_clock_guard g₀ _ _ x _ _ hU hS hv logClock)
    (kernel_clock_guard g₀ _ K _ x _ _ hU hS hv kernelClock))

/-! ### The pole contradiction -/

/-- `P ≥ 45` from the lower bound `final` on `P`. -/
theorem final_large (g₀ : Grid) (c : PTm 1) (P x : PTm n)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g₀) (capLength c) x)) P) :
    Γ ⊢[PRAAx] le (num 45) P := by
  ipra_le sl final+20*𝔞 (lengthSum (capAt c x))+5*𝔞 (slackOffset (stageGrid g₀) (capLength c) x)+215

/-- `window_stage_pole_contradiction` with the window guards discharged by the clock programs. -/
theorem window_guards_pole_contradiction (g₀ : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B K : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g₀) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (logGuards : Γ ⊢[PRAAx] onSchedule T
      (logGuard g₀
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (taylorRadius (constantCap c) (stageGrid g₀) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x)))
        (Syn.shift x)))
    (offset : Γ ⊢[PRAAx] offsetRoom g₀ x)
    (saturation : Γ ⊢[PRAAx] kernelRoom g₀ T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g₀) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g₀) (capLength c) x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g₀.kernelDenominator x))
    (hK : Γ ⊢[PRAAx] le (scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x)+
        scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x)
      (K*(scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x)))
    (logClock : Γ ⊢[PRAAx] le (windowLogClock g₀ c T P x) (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x)))
    (kernelClock : Γ ⊢[PRAAx] le (windowKernelClock g₀ c T P K x) (scalarAt g₀.kernelClock x)) :
    Γ ⊢[PRAAx] φ := by
  have h45 := final_large g₀ c P x final
  have hw' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt g₀.kernelDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hw.shift
  have hK' : Γ.map Fm.shift ⊢[PRAAx] le (scalarAt g₀.kernelNumerator (Syn.shift x)*(two*scalarAt g₀.shiftDenominator (Syn.shift x))+
        scalarAt g₀.shiftNumerator (Syn.shift x)*scalarAt g₀.kernelDenominator (Syn.shift x))
      (Syn.shift K*(scalarAt g₀.shiftNumerator (Syn.shift x)*scalarAt g₀.kernelDenominator (Syn.shift x))) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, LeanProofs.IPRA.PTm.subst_add,
      LeanProofs.IPRA.PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hK.shift
  have h45' : Γ.map Fm.shift ⊢[PRAAx] le (num 45) (Syn.shift P) := by
    simpa only [Fm.shift, subst_le, Syn.shift, LeanProofs.IPRA.PTm.subst_num] using h45.shift
  have logClock' : Γ.map Fm.shift ⊢[PRAAx] le (windowLogClock g₀ c (Syn.shift T) (Syn.shift P) (Syn.shift x))
      (monus (scalarAt g₀.logClock (Syn.shift x)) (scalarAt g₀.gridClock (Syn.shift x))) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, subst_windowLogClock,
      LeanProofs.IPRA.PTm.subst_monus] using logClock.shift
  have kernelClock' : Γ.map Fm.shift ⊢[PRAAx] le (windowKernelClock g₀ c (Syn.shift T) (Syn.shift P) (Syn.shift K) (Syn.shift x))
      (scalarAt g₀.kernelClock (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, subst_windowKernelClock] using kernelClock.shift
  refine window_stage_pole_contradiction g₀ phase c G T P x B K φ density germs guards ?_ logGuards offset
    saturation hC₀ initial hs hn hC hcan germ final hc witness
  refine .allI (.impI ?_)
  have hu : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx]
      le one (scalarAt (atDatum g₀.shiftNumerator) (pairT (var 0) (Syn.shift x))) :=
    (guards.allOpen.wk.impE Prf.hyp0).andE₂.andE₁
  have hv : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator (Syn.shift x)) :=
    (logGuards.allOpen.wk.impE Prf.hyp0).andE₁
  exact stage_window_guards g₀ c (var 0) (Syn.shift T) (Syn.shift P) (Syn.shift x) (Syn.shift K) Prf.hyp0
    (le_congr (.eqRefl _) (at_stage g₀.shiftNumerator (var 0) (Syn.shift x)) hu) hv hw'.wk hK'.wk h45'.wk
    logClock'.wk kernelClock'.wk

/-- `J + c ≤ (J + 1) c` for `c ≥ 1`. -/
theorem bound_room (J c : PTm n) (hc : Γ ⊢[PRAAx] le one c) : Γ ⊢[PRAAx] le (J+c) ((J+one)*c) := by
  ipra_le 𝔞 J*sl hc

/-- `window_guards_pole_contradiction` with the bound `K = j₀·2v₀ + 1`: the hypothesis `hK` is
derived from `u₀ w₀ ≥ 1`. -/
theorem window_bound_pole_contradiction (g₀ : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g₀) (windowProgram (stageGrid g₀) (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g₀) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (logGuards : Γ ⊢[PRAAx] onSchedule T
      (logGuard g₀
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (taylorRadius (constantCap c) (stageGrid g₀) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x)))
        (Syn.shift x)))
    (offset : Γ ⊢[PRAAx] offsetRoom g₀ x)
    (saturation : Γ ⊢[PRAAx] kernelRoom g₀ T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
        (inst3 (windowProgram (stageGrid g₀) (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g₀) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g₀) (capLength c) x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀))) (inst3 (windowProgram (stageGrid g₀) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g₀.kernelDenominator x))
    (logClock : Γ ⊢[PRAAx] le (windowLogClock g₀ c T P x) (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x)))
    (kernelClock : Γ ⊢[PRAAx] le (windowKernelClock g₀ c T P (windowBound g₀ x) x) (scalarAt g₀.kernelClock x)) :
    Γ ⊢[PRAAx] φ := by
  have h45 := final_large g₀ c P x final
  have hw' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt g₀.kernelDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hw.shift
  have h45' : Γ.map Fm.shift ⊢[PRAAx] le (num 45) (Syn.shift P) := by
    simpa only [Fm.shift, subst_le, Syn.shift, LeanProofs.IPRA.PTm.subst_num] using h45.shift
  have logClock' : Γ.map Fm.shift ⊢[PRAAx] le (windowLogClock g₀ c (Syn.shift T) (Syn.shift P) (Syn.shift x))
      (monus (scalarAt g₀.logClock (Syn.shift x)) (scalarAt g₀.gridClock (Syn.shift x))) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, subst_windowLogClock,
      LeanProofs.IPRA.PTm.subst_monus] using logClock.shift
  have kernelClock' : Γ.map Fm.shift ⊢[PRAAx] le (windowKernelClock g₀ c (Syn.shift T) (Syn.shift P) (windowBound g₀ (Syn.shift x)) (Syn.shift x))
      (scalarAt g₀.kernelClock (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, subst_windowKernelClock, subst_windowBound] using kernelClock.shift
  refine window_stage_pole_contradiction g₀ phase c G T P x B (windowBound g₀ x) φ density germs guards ?_ logGuards offset
    saturation hC₀ initial hs hn hC hcan germ final hc witness
  refine .allI (.impI ?_)
  have hu0 : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx]
      le one (scalarAt (atDatum g₀.shiftNumerator) (pairT (var 0) (Syn.shift x))) :=
    (guards.allOpen.wk.impE Prf.hyp0).andE₂.andE₁
  have hu : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx] le one (scalarAt g₀.shiftNumerator (Syn.shift x)) :=
    le_congr (.eqRefl _) (at_stage g₀.shiftNumerator (var 0) (Syn.shift x)) hu0
  have hv : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator (Syn.shift x)) :=
    (logGuards.allOpen.wk.impE Prf.hyp0).andE₁
  have huw := positive_product _ _ hu hw'.wk
  have hK : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (scalarAt g₀.kernelNumerator (Syn.shift x)*(two*scalarAt g₀.shiftDenominator (Syn.shift x))+
          scalarAt g₀.shiftNumerator (Syn.shift x)*scalarAt g₀.kernelDenominator (Syn.shift x))
        (windowBound g₀ (Syn.shift x)*(scalarAt g₀.shiftNumerator (Syn.shift x)*scalarAt g₀.kernelDenominator (Syn.shift x))) := by
    unfold windowBound
    exact bound_room _ _ huw
  have hK' : (lt (var 0) (Syn.shift T) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (scalarAt g₀.kernelNumerator (Syn.shift x)*(two*scalarAt g₀.shiftDenominator (Syn.shift x))+
          scalarAt g₀.shiftNumerator (Syn.shift x)*scalarAt g₀.kernelDenominator (Syn.shift x))
        (Syn.shift (windowBound g₀ x)*(scalarAt g₀.shiftNumerator (Syn.shift x)*scalarAt g₀.kernelDenominator (Syn.shift x))) := by
    simpa only [Syn.shift, subst_windowBound] using hK
  exact stage_window_guards g₀ c (var 0) (Syn.shift T) (Syn.shift P) (Syn.shift x) (Syn.shift (windowBound g₀ x)) Prf.hyp0
    hu hv hw'.wk hK' h45'.wk logClock'.wk
    (by simpa only [Syn.shift, subst_windowBound] using kernelClock'.wk)

#print axioms stage_window_guards
#print axioms window_guards_pole_contradiction
#print axioms window_bound_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowGuardsPole
