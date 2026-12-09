import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockNodesStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockJoinClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockJoinWindows

/-!
# The horizon conjunct of the log guard on the anchored one-block grid

`KernelExpLog.logGuard g₀ M R s x` contains the horizon inequality `m' (N_M + b') ≤ H` of the grid
`g₀ = anchorGrid G r`: `b' = 2^r b` the denominator of the anchor, `m' = 4 · 2^(p ∸ (v + r))` its
mesh, `N_M = b + o + M` the node `M`, `H` the harmonic horizon of the source (not its factorial).

Proved here, as object derivations for free terms:

* `anchored_horizon_of`: for every grid `G` and anchor `r`, if `v + r ≤ p` (`clockRoom`),
  `2^r b ≤ b + o ≤ 2 · 2^r b` (`anchorRoom`), `M ≤ 2^(D_A) · 2^r b` (the anchored window of the
  argument floor `A`), `mesh p · (S + 1) ≤ H` and `4 · 2^(D_A) ≤ S + 1`, then `m' (N_M + b') ≤ H`.
  Proof: `o' ≤ b'` (`AnchoredChainGrid.anchor_offset_room`), so `N_M + b' = b' + o' + M + b' ≤
  4 · 2^(D_A) b'`, and `b' m' = mesh p` (`v + r ≤ p`);
* `clock_log_horizon`: on the anchored one-block grid `anchorGrid (clockGrid g s₀ F) (clockAnchor g s₀ F)`
  of `OneBlockJoinClock`, for every `M` below the anchored window of the demand bound `F(x)`, the
  horizon inequality holds outright. The two numerical inputs: `mesh p · (S + 1) ≤ H`
  (`BlockGridRoom.source_horizon_floor`, `S` the coarse denominator of the shared grid) and
  `4 · 2^D ≤ 2^(3 M_b) = (2^(M_b))^3 ≤ S` (the scale of the frozen configuration is `2^(M_b)`,
  `M_b = D + L + 1` the block number, `D` the doubling budget of `F(x)`);
* `schedule_horizon`: the horizon inequality of every stage of the schedule at the window of the next
  stage, when the floor of the stage zero is at most `F(x)` (`OneBlockJoinWindows.anchored_window_le`).

Not proved here: nothing is assumed beyond the displayed hypotheses (`hF` in `schedule_horizon`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockNodesHorizon

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderDyadicCutoffBound (dyadic_mesh_factor meshFactor)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale)
open PrimeRemainderPairedSourceConfiguration (Inputs commonGrid coarse_grid_paid harmonic_horizons_paid)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (demand)
open ActualScheduleWindow (windowAt windowProgram)
open ActualScheduleFamily (baseDoublings doublings_stage)
open BlockCoverFloor (scheduleFloor subst_scheduleFloor)
open BlockCoverStage (node_den_stage)
open BlockGridChoice (blockNumber block_number_at)
open BlockGridRoom (coarse_floor_ge frozen_scale_eq source_horizon_floor)
open NearRowsBlockGrid (blockConfig)
open NodeArgumentsHarmonic (offsetRoom)
open OneBlockChoice (oneChosen oneFloor oneRep orderGrid)
open OneBlockJoinClock (clockInputs clockGrid clockAnchor clock_room clock_anchor_room)
open OneBlockJoinWindows (anchored_window_le)
open AnchoredChainGrid (anchorGrid anchor_den_at anchor_clock_at anchor_offset_room anchorRoom clockRoom
  anchoredStage)
open OneBlockNodesStage (horizonRoom)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Arithmetic -/

theorem sum_bound (a o N D : PTm n) (ho : Γ ⊢[PRAAx] le o a) (hN : Γ ⊢[PRAAx] le N (D*a))
    (ha : Γ ⊢[PRAAx] le a (D*a)) : Γ ⊢[PRAAx] le (a+(o+N)+a) (num 4*(D*a)) := by
  ipra_le sl ho+sl hN+3*sl ha

theorem rearrange (m D a : PTm n) : Γ ⊢[PRAAx] m*(num 4*(D*a)) ≐ (num 4*D)*(a*m) := by ipra_ring

theorem three_room (D L : PTm n) : Γ ⊢[PRAAx] le (succ (succ D)) (succ (D+L)*num 3) := by
  ipra_le 2*𝔞 D+3*𝔞 L+1

theorem four_room (D S : PTm n) (h : Γ ⊢[PRAAx] le (D*two*two) S) : Γ ⊢[PRAAx] le (num 4*D) (succ S) := by
  ipra_le sl h+1

/-! ### Any anchored grid -/

/-- **The horizon inequality of the anchored grid** from the clock and anchor guards, the window
bound and two numerical inequalities. -/
theorem anchored_horizon_of (G : Grid) (r : PTm 1) (A N x S : PTm n)
    (hc : Γ ⊢[PRAAx] clockRoom G r x) (room : Γ ⊢[PRAAx] anchorRoom G r x)
    (hN : Γ ⊢[PRAAx] le N (windowAt (anchoredStage G r) A x))
    (hH : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (scalarAt G.logClock x)*succ S) (scalarAt G.source.horizon x))
    (hP : Γ ⊢[PRAAx] le (num 4*pw two (baseDoublings (anchorGrid G r) A x)) (succ S)) :
    Γ ⊢[PRAAx] horizonRoom (anchorGrid G r) N x := by
  let p := scalarAt G.logClock x
  let a := pw two (scalarAt G.gridClock x+scalarAt r x)
  let dA := baseDoublings (anchorGrid G r) A x
  let D2 := pw two dA
  have ea : nodeDen (anchorGrid G r) x = a := anchor_den_at G r x
  have hmesh : Γ ⊢[PRAAx] GammaEulerConstantName.mesh p ≐ a*meshScale (anchorGrid G r) x := by
    have h := (dyadic_mesh_factor (Γ := Γ) p (scalarAt G.gridClock x+scalarAt r x) hc).andE₂
    show Γ ⊢[PRAAx] GammaEulerConstantName.mesh p ≐
      a*meshFactor (scalarAt (anchorGrid G r).logClock x) (scalarAt (anchorGrid G r).gridClock x)
    rw [anchor_clock_at]
    exact h
  have hb : Γ ⊢[PRAAx] nodeDen (anchoredStage G r) (pairT zero x) ≐ a := by
    have h := node_den_stage (Γ := Γ) (anchorGrid G r) zero x
    rw [ea] at h
    exact h
  have hd : Γ ⊢[PRAAx] ActualScheduleWindow.doublings (anchoredStage G r) A x ≐ dA := doublings_stage _ A x
  have hW : Γ ⊢[PRAAx] windowAt (anchoredStage G r) A x ≐ D2*a := congrMul (congrAp2 powF hd (.eqRefl two)) hb
  have hNa : Γ ⊢[PRAAx] le N (D2*a) := le_congr (.eqRefl _) hW hN
  have ha : Γ ⊢[PRAAx] le a (D2*a) := le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a (unit_positive dA))
  have hoff : Γ ⊢[PRAAx] le (scalarAt (anchorGrid G r).offset x) a := by
    have h := anchor_offset_room G r x room
    unfold offsetRoom at h
    rw [ea] at h
    exact h
  have hsum : Γ ⊢[PRAAx] le (nodeNum (anchorGrid G r) N x+nodeDen (anchorGrid G r) x) (num 4*(D2*a)) := by
    show Γ ⊢[PRAAx] le (nodeDen (anchorGrid G r) x+(scalarAt (anchorGrid G r).offset x+N)+nodeDen (anchorGrid G r) x) _
    rw [ea]
    exact sum_bound _ _ _ _ hoff hNa ha
  have hm := mul_le_mul_left (meshScale (anchorGrid G r) x) hsum
  have e2 : Γ ⊢[PRAAx] meshScale (anchorGrid G r) x*(num 4*(D2*a)) ≐ (num 4*D2)*GammaEulerConstantName.mesh p :=
    (rearrange _ D2 a).eqTrans (congrMul (.eqRefl _) hmesh.eqSymm)
  have h3 : Γ ⊢[PRAAx] le ((num 4*D2)*GammaEulerConstantName.mesh p) (succ S*GammaEulerConstantName.mesh p) :=
    mul_le_mul_right _ hP
  have h4 : Γ ⊢[PRAAx] le (succ S*GammaEulerConstantName.mesh p) (scalarAt G.source.horizon x) :=
    le_congr (mul_comm _ _) (.eqRefl _) hH
  exact le_trans (le_congr (.eqRefl _) e2 hm) (le_trans h3 h4)

/-! ### The anchored one-block grid -/

/-- **The horizon inequality on the anchored one-block grid** at every `M` below the anchored window
of the demand bound: no hypothesis. -/
theorem clock_log_horizon (g : Grid) (s₀ : Inputs) (F : PTm 1) (N x : PTm n)
    (hN : Γ ⊢[PRAAx] le N (windowAt (anchoredStage (clockGrid g s₀ F) (clockAnchor g s₀ F)) (scalarAt F x) x)) :
    Γ ⊢[PRAAx] horizonRoom (anchorGrid (clockGrid g s₀ F) (clockAnchor g s₀ F)) N x := by
  let s₁ := clockInputs g s₀ F
  let g₁ := orderGrid g F
  let L₁ := oneFloor g s₁ F
  let s := blockConfig (oneChosen g s₁ F) s₁ (oneRep g s₁ F)
  let S := scalarAt (commonGrid s).denominator x
  let Mb := scalarAt (blockNumber g₁ F L₁) x
  let Lx := scalarAt L₁ x
  let D := baseDoublings (anchorGrid (clockGrid g s₀ F) (clockAnchor g s₀ F)) (scalarAt F x) x
  have hH : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (scalarAt (clockGrid g s₀ F).logClock x)*succ S)
      (scalarAt (clockGrid g s₀ F).source.horizon x) :=
    le_trans (source_horizon_floor s s.leftModulus x) (harmonic_horizons_paid s x).andE₁
  have hS0 : Γ ⊢[PRAAx] le (pw (scalarAt s.geometry.scale x) (num 3)) S :=
    le_trans (coarse_floor_ge _ _ _ _ _) (coarse_grid_paid s x).andE₂.andE₂
  have hS : Γ ⊢[PRAAx] le (pw (pw two Mb) (num 3)) S :=
    le_congr (congrAp2 powF (.eqRefl _) (frozen_scale_eq g₁ s₁ F L₁ x)) (.eqRefl _) hS0
  have hMeq : Γ ⊢[PRAAx] Mb ≐ succ (D+Lx) := by
    show Γ ⊢[PRAAx] scalarAt (blockNumber g₁ F L₁) x ≐ _
    rw [block_number_at]; exact .eqRefl _
  have hle : Γ ⊢[PRAAx] le (succ (succ D)) (Mb*num 3) :=
    le_congr (.eqRefl _) (congrMul hMeq.eqSymm (.eqRefl _)) (three_room D Lx)
  have hpow : Γ ⊢[PRAAx] le (pw two (succ (succ D))) (pw two (Mb*num 3)) := pw_le_pw_exp Common.one_le_two hle
  have e4 : Γ ⊢[PRAAx] pw two (succ (succ D)) ≐ pw two D*two*two :=
    (pw_succ two _).eqTrans (congrMul (pw_succ two D) (.eqRefl two))
  have eY : Γ ⊢[PRAAx] pw (pw two Mb) (num 3) ≐ pw two (Mb*num 3) := pw_pow two Mb (num 3)
  have h1 : Γ ⊢[PRAAx] le (pw two D*two*two) S := le_congr e4 (.eqRefl _) (le_trans hpow (le_congr eY (.eqRefl _) hS))
  have hP : Γ ⊢[PRAAx] le (num 4*pw two D) (succ S) := four_room _ _ h1
  exact anchored_horizon_of (clockGrid g s₀ F) (clockAnchor g s₀ F) (scalarAt F x) N x S (clock_room g s₀ F x)
    (clock_anchor_room g s₀ F x) hN hH hP

/-- **The horizon inequality of every stage of the schedule**, at the window of the next stage. -/
theorem schedule_horizon (g : Grid) (s₀ : Inputs) (F : PTm 1) (cap : PTm 2) (extra : PTm 3) (T P x : PTm n)
    (hF : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) (scalarAt F x)) :
    Γ ⊢[PRAAx] onSchedule T (horizonRoom (anchorGrid (clockGrid g s₀ F) (clockAnchor g s₀ F))
      (inst3 (windowProgram (anchoredStage (clockGrid g s₀ F) (clockAnchor g s₀ F)) cap) (succ (var 0))
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
      (Syn.shift x)) := by
  have hF' : Γ.map Fm.shift ⊢[PRAAx]
      le (scheduleFloor cap extra (Syn.shift T) (Syn.shift P) zero (Syn.shift x)) (scalarAt F (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scheduleFloor, PTm.subst_zero, Syn.shift, subst_scalarAt] using hF.shift
  refine .allI (.impI ?_)
  exact clock_log_horizon g s₀ F _ (Syn.shift x)
    (anchored_window_le (clockGrid g s₀ F) (clockAnchor g s₀ F) cap extra (Syn.shift T) (Syn.shift P) (succ (var 0))
      (Syn.shift x) (scalarAt F (Syn.shift x)) Prf.hyp0 hF'.wk)

#print axioms anchored_horizon_of
#print axioms clock_log_horizon
#print axioms schedule_horizon

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockNodesHorizon
