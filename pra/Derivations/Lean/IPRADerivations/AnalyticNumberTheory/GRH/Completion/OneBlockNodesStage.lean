import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowGuardsPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainArguments

/-!
# The node comparison and the log guard of an anchored stage family from clock bounds

Notation of `AnchoredChainGrid`: a base grid `G`, an anchor exponent `r`, and the anchored grid
`g₀ = anchorGrid G r` (dyadic clock `v + r`, kernels and Taylor arguments measured from the anchor
`2^r b`). On the slack schedule of the stage family `stageGrid g₀` (cap `constantCap c`, slack
`taylorSlack (constantCap c) (stageGrid g₀) (capLength c)`, final stage `T`, final demand `P`) write, for
a stage `t`, `k_t` the demand of the stage `t + 1`, `M_t` the window of the stage `t + 1`, `R_t` the
Taylor radius, `s_t + 1` the node precision and `d_t` the order of the stage `t`. At the base datum
`x`: the shift `u₀/v₀`, the kernel denominator `w₀`, the kernel clock `q`, the log clock `p` and the
grid clock `v + r` of `g₀`; `topRadius`, `topPrecision`, `windowLogClock`, `windowKernelClock`,
`windowBound` are the programs of `WindowGuardsPole`.

Proved here, as object derivations for free terms:

* `guard_scale`, `unit_four`: arithmetic used to pass from the log clock guard of `WindowLogNode`
  (`3^(R+1) · 7u · 2^(S+4) ≤ 2^P v₀`) to the last conjunct of `KernelExpLog.logGuard`
  (`3^(R+1) · 8u · 2^(S+1) ≤ 2^P · 2v₀`);
* `stage_log_guard`: `logGuard g₀ M_t R_t (s_t+1) x` for `t < T` from `1 ≤ v₀`, the horizon
  inequality `m (N_(M_t) + b) ≤ H` of `g₀`, and `windowLogClock ≤ p ∸ (v + r)`;
* `stage_nodes`: for `t < T`, the conjunction of `logGuard g₀ M_t R_t (s_t+1) x` and
  `windowLog g₀ M_t t d_t (s_t+1) x`, from `sourceReady G x`, `clockRoom G r x`, `anchorRoom G r x`,
  `u₀, v₀, w₀ ≥ 1`, `P ≥ 45`, the horizon inequality, `windowLogClock ≤ p ∸ (v + r)` and
  `windowKernelClock (K = windowBound) ≤ q`. The node input is `WindowLogNode.window_log` with
  `halfLog` from `AnchoredChainArguments.half_bounded_anchored` and `WindowLogPole.half_log`, and
  the three window guards from `WindowGuardsPole.stage_window_guards` at `K = j₀·2v₀ + 1`
  (`j₀·2v₀ + u₀w₀ ≤ K u₀w₀` from `u₀w₀ ≥ 1`);
* `schedule_nodes`: the same on the whole schedule (`onSchedule T`), with the horizon inequality
  on the schedule as hypothesis.

Not proved here: the displayed hypotheses of `stage_nodes` and `schedule_nodes` (they are
discharged for the one-block grid in `OneBlockNodesHorizon`, `OneBlockNodesClocks` and
`OneBlockNodesJoin`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockNodesStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (positive_product)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale sourceReady subst_sourceReady)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (demand degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open ChartRecentringGuard (constantCap)
open SlackScheduleProgram (taylorSlack taylorRadius nodePrecision)
open MomentCapsSchedule (capLength)
open KernelExpLog (logGuard windowLog)
open KernelExpPole (half_bounded_base)
open WindowLogNode (window_log)
open WindowLogPole (half_log)
open WindowGuardsHorizon (radius_le_top horizon_le_top precision_le_top)
open WindowGuardsClock (log_clock_guard)
open WindowGuardsPole (topRadius topPrecision windowLogClock subst_windowLogClock windowKernelClock
  subst_windowKernelClock windowBound subst_windowBound stage_window_guards bound_room)
open AnchoredChainGrid (anchorGrid anchorRoom subst_anchorRoom clockRoom subst_clockRoom)
open AnchoredChainArguments (half_bounded_anchored)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The stage quantities -/

/-- The demand program of the slack schedule of the stage family of `g₀`. -/
abbrev stageDemand (g₀ : Grid) (c : PTm 1) : PR 3 :=
  demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c))

/-- `k_t`: the demand of the stage `t + 1`. -/
abbrev stageK (g₀ : Grid) (c : PTm 1) (T P t x : PTm n) : PTm n := horizon (stageDemand g₀ c) T P (succ t) x

/-- `M_t`: the window of the stage `t + 1`. -/
abbrev stageM (g₀ : Grid) (c : PTm 1) (T P t x : PTm n) : PTm n :=
  inst3 (windowProgram (stageGrid g₀) (constantCap c)) (succ t) (stageK g₀ c T P t x) x

/-- `R_t`: the Taylor radius of the stage `t`. -/
abbrev stageR (g₀ : Grid) (c : PTm 1) (T P t x : PTm n) : PTm n :=
  taylorRadius (constantCap c) (stageGrid g₀) t (stageK g₀ c T P t x) x

/-- `s_t + 1`: the node precision of the stage `t`, plus one. -/
abbrev stageS (g₀ : Grid) (c : PTm 1) (T P t x : PTm n) : PTm n :=
  succ (nodePrecision (capLength c) (stageK g₀ c T P t x) (inst3 degreeProgram (succ t) (stageK g₀ c T P t x) x) x)

/-- `d_t`: the order of the stage `t`. -/
abbrev stageD (g₀ : Grid) (c : PTm 1) (T P t x : PTm n) : PTm n :=
  inst3 degreeProgram t (ap3 (stageDemand g₀ c) t (stageK g₀ c T P t x) x) x

/-- The horizon inequality of the log guard at the window `M`: `m (N_M + b) ≤ H`. -/
abbrev horizonRoom (g₀ : Grid) (M x : PTm n) : Fm PTm n :=
  le (meshScale g₀ x*(nodeNum g₀ M x+nodeDen g₀ x)) (scalarAt g₀.source.horizon x)

/-! ### Arithmetic -/

/-- `X · 7u · 8Z ≤ Q v` gives `X · 8u · Z ≤ Q · 2v`. -/
theorem guard_scale (X u Z Q v : PTm n) (h : Γ ⊢[PRAAx] le (X*(num 7*u)*(Z*two*two*two)) (Q*v)) :
    Γ ⊢[PRAAx] le (X*(num 8*(one*u))*Z) (Q*(two*v)) := by
  ipra_le 2*sl h+104*𝔞 X*𝔞 u*𝔞 Z

/-- `2^(S+4) = 2^(S+1) · 2 · 2 · 2`. -/
theorem unit_four (S : PTm n) : Γ ⊢[PRAAx] unit (succ (succ (succ (succ S)))) ≐ unit (succ S)*two*two*two :=
  (pw_succ two _).eqTrans (congrMul ((pw_succ two _).eqTrans (congrMul (pw_succ two _) (.eqRefl two))) (.eqRefl two))

/-! ### One stage -/

/-- **The log guard of the stage `t`** from `1 ≤ v₀`, the horizon inequality and the log clock
bound. -/
theorem stage_log_guard (g₀ : Grid) (c : PTm 1) (t T P x : PTm n) (ht : Γ ⊢[PRAAx] lt t T)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x))
    (hH : Γ ⊢[PRAAx] horizonRoom g₀ (stageM g₀ c T P t x) x)
    (logClock : Γ ⊢[PRAAx] le (windowLogClock g₀ c T P x) (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x))) :
    Γ ⊢[PRAAx] logGuard g₀ (stageM g₀ c T P t x) (stageR g₀ c T P t x) (stageS g₀ c T P t x) x := by
  have hR : Γ ⊢[PRAAx] le (stageR g₀ c T P t x) (topRadius g₀ c T P x) :=
    radius_le_top (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c)) (stageGrid g₀) t T P x ht
  have hkH := horizon_le_top (Γ := Γ) (constantCap c) (taylorSlack (constantCap c) (stageGrid g₀) (capLength c)) T P (succ t) x
  have hs := precision_le_top (Γ := Γ) (capLength c) t _ _ x hkH
  have hS : Γ ⊢[PRAAx] le (stageS g₀ c T P t x) (topPrecision g₀ c T P x+one) := by
    unfold topPrecision
    dsimp only [stageS, stageK, stageDemand]
    ipra_le sl hs
  have hR1 : Γ ⊢[PRAAx] le (stageR g₀ c T P t x) (topRadius g₀ c T P x+one) := le_trans hR (le_add_right _ _)
  have lc := log_clock_guard g₀ (stageR g₀ c T P t x) (stageS g₀ c T P t x) x _ _ hR1 hS hv logClock
  unfold WindowLogNode.logClockGuard at lc
  have lc' := le_congr (congrMul (.eqRefl _) (unit_four (Γ := Γ) (stageS g₀ c T P t x))) (.eqRefl _) lc
  unfold logGuard
  exact .andI hv (.andI hH (guard_scale _ _ _ _ _ lc'))

/-- **The log guard and the node comparison of the stage `t`.** -/
theorem stage_nodes (G : Grid) (r c : PTm 1) (t T P x : PTm n) (ht : Γ ⊢[PRAAx] lt t T)
    (hs : Γ ⊢[PRAAx] sourceReady G x) (hc : Γ ⊢[PRAAx] clockRoom G r x) (room : Γ ⊢[PRAAx] anchorRoom G r x)
    (hu : Γ ⊢[PRAAx] le one (scalarAt G.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (h45 : Γ ⊢[PRAAx] le (num 45) P)
    (hH : Γ ⊢[PRAAx] horizonRoom (anchorGrid G r) (stageM (anchorGrid G r) c T P t x) x)
    (logClock : Γ ⊢[PRAAx] le (windowLogClock (anchorGrid G r) c T P x)
      (monus (scalarAt (anchorGrid G r).logClock x) (scalarAt (anchorGrid G r).gridClock x)))
    (kernelClock : Γ ⊢[PRAAx] le (windowKernelClock (anchorGrid G r) c T P (windowBound (anchorGrid G r) x) x)
      (scalarAt (anchorGrid G r).kernelClock x)) :
    Γ ⊢[PRAAx] logGuard (anchorGrid G r) (stageM (anchorGrid G r) c T P t x) (stageR (anchorGrid G r) c T P t x)
        (stageS (anchorGrid G r) c T P t x) x ⋏
      windowLog (anchorGrid G r) (stageM (anchorGrid G r) c T P t x) t (stageD (anchorGrid G r) c T P t x)
        (stageS (anchorGrid G r) c T P t x) x := by
  have guard := stage_log_guard (anchorGrid G r) c t T P x ht hv hH logClock
  have half := half_bounded_anchored G r (constantCap c) t (stageK (anchorGrid G r) c T P t x) x hs hc room hu
  have half₀ := half_bounded_base (anchorGrid G r) _ t x _ half
  have hl := half_log (anchorGrid G r) _ _ (stageS (anchorGrid G r) c T P t x) x half₀ guard
  have huw : Γ ⊢[PRAAx] le one (scalarAt G.shiftNumerator x*scalarAt G.kernelDenominator x) := positive_product _ _ hu hw
  have hK : Γ ⊢[PRAAx] le (scalarAt (anchorGrid G r).kernelNumerator x*(two*scalarAt (anchorGrid G r).shiftDenominator x)+
        scalarAt (anchorGrid G r).shiftNumerator x*scalarAt (anchorGrid G r).kernelDenominator x)
      (windowBound (anchorGrid G r) x*(scalarAt (anchorGrid G r).shiftNumerator x*scalarAt (anchorGrid G r).kernelDenominator x)) := by
    unfold windowBound
    exact bound_room _ _ huw
  have win := stage_window_guards (anchorGrid G r) c t T P x (windowBound (anchorGrid G r) x) ht hu hv hw hK h45
    logClock kernelClock
  exact .andI guard (window_log (anchorGrid G r) _ t _ _ x _ _ hl win.andE₁ win.andE₂.andE₁ win.andE₂.andE₂)

/-! ### The schedule -/

/-- **The log guards and the node comparisons on the whole schedule.** -/
theorem schedule_nodes (G : Grid) (r c : PTm 1) (T P x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady G x) (hc : Γ ⊢[PRAAx] clockRoom G r x) (room : Γ ⊢[PRAAx] anchorRoom G r x)
    (hu : Γ ⊢[PRAAx] le one (scalarAt G.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (h45 : Γ ⊢[PRAAx] le (num 45) P)
    (hH : Γ ⊢[PRAAx] onSchedule T
      (horizonRoom (anchorGrid G r) (stageM (anchorGrid G r) c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x))
        (Syn.shift x)))
    (logClock : Γ ⊢[PRAAx] le (windowLogClock (anchorGrid G r) c T P x)
      (monus (scalarAt (anchorGrid G r).logClock x) (scalarAt (anchorGrid G r).gridClock x)))
    (kernelClock : Γ ⊢[PRAAx] le (windowKernelClock (anchorGrid G r) c T P (windowBound (anchorGrid G r) x) x)
      (scalarAt (anchorGrid G r).kernelClock x)) :
    Γ ⊢[PRAAx] onSchedule T
      (logGuard (anchorGrid G r) (stageM (anchorGrid G r) c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x))
          (stageR (anchorGrid G r) c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x))
          (stageS (anchorGrid G r) c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)) (Syn.shift x) ⋏
        windowLog (anchorGrid G r) (stageM (anchorGrid G r) c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x))
          (var 0) (stageD (anchorGrid G r) c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x))
          (stageS (anchorGrid G r) c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)) (Syn.shift x)) := by
  have hs' : Γ.map Fm.shift ⊢[PRAAx] sourceReady G (Syn.shift x) := by
    simpa only [Fm.shift, subst_sourceReady, Syn.shift] using hs.shift
  have hc' : Γ.map Fm.shift ⊢[PRAAx] clockRoom G r (Syn.shift x) := by
    simpa only [Fm.shift, subst_clockRoom, Syn.shift] using hc.shift
  have room' : Γ.map Fm.shift ⊢[PRAAx] anchorRoom G r (Syn.shift x) := by
    simpa only [Fm.shift, subst_anchorRoom, Syn.shift] using room.shift
  have hu' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt G.shiftNumerator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hu.shift
  have hv' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt G.shiftDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hv.shift
  have hw' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt G.kernelDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hw.shift
  have h45' : Γ.map Fm.shift ⊢[PRAAx] le (num 45) (Syn.shift P) := by
    simpa only [Fm.shift, subst_le, Syn.shift, LeanProofs.IPRA.PTm.subst_num] using h45.shift
  have logClock' : Γ.map Fm.shift ⊢[PRAAx] le (windowLogClock (anchorGrid G r) c (Syn.shift T) (Syn.shift P) (Syn.shift x))
      (monus (scalarAt (anchorGrid G r).logClock (Syn.shift x)) (scalarAt (anchorGrid G r).gridClock (Syn.shift x))) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, subst_windowLogClock,
      LeanProofs.IPRA.PTm.subst_monus] using logClock.shift
  have kernelClock' : Γ.map Fm.shift ⊢[PRAAx] le (windowKernelClock (anchorGrid G r) c (Syn.shift T) (Syn.shift P)
      (windowBound (anchorGrid G r) (Syn.shift x)) (Syn.shift x)) (scalarAt (anchorGrid G r).kernelClock (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, Syn.shift, subst_scalarAt, subst_windowKernelClock, subst_windowBound]
      using kernelClock.shift
  refine .allI (.impI ?_)
  exact stage_nodes G r c (var 0) (Syn.shift T) (Syn.shift P) (Syn.shift x) Prf.hyp0 hs'.wk hc'.wk room'.wk
    hu'.wk hv'.wk hw'.wk h45'.wk (hH.allOpen.wk.impE Prf.hyp0) logClock'.wk kernelClock'.wk

#print axioms stage_log_guard
#print axioms stage_nodes
#print axioms schedule_nodes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockNodesStage
