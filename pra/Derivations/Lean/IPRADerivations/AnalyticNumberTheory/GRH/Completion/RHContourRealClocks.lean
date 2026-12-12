import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockNodesStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealHorizon

/-! Pay the real kernel shifts on a constant-cap schedule from
the two precision clocks and the largest window. The real axis uses
the base grid, so there is no extra anchor or density comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealClocks

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleAssembly (onSchedule)
open ActualScheduleFamily (stageGrid source_ready_stage)
open BlockCoverFloor (firstWindow scheduleFloor subst_scheduleFloor subst_firstWindow schedule_window_le
  stage_window_le stage_guards)
open ChartRecentringGuard (constantCap constant_cap_at capAt lengthSum subst_capAt subst_lengthSum)
open FinitePolePilotTail (positive_terms_mono)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open KernelExpLog (window_shift_of_log)
open KernelExpPole (half_bounded_base)
open KernelExpWeights (windowShift)
open MomentCapsSchedule (capLength cap_length_room)
open NodeArgumentsHarmonic (offsetRoom subst_offsetRoom stage_half_bounded)
open OneBlockNodesStage (stageDemand stageK stageM stageD stageS stageR stage_log_guard)
open PrimeRemainderDyadicLaplaceQuadrature (Grid sourceReady subst_sourceReady)
open RHContourRealHorizon (tall subst_tall grid logarithms)
open RHContourRealStep (inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open SlackScheduleGuard (slack_guard_of_room slack_stage_room)
open SlackScheduleProgram (taylorSlack slackOffset subst_slackOffset)
open SlackScheduleStage (kernelRoom subst_kernelRoom kernelUnsaturated)
open WideCapAssembly (wideGermInputs)
open WindowGuardsPole (windowLogClock windowKernelClock windowBound stage_window_guards
  subst_windowLogClock subst_windowKernelClock subst_windowBound bound_room final_large)
open WindowLogNode (window_log)
open WindowLogPole (half_log)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (c : PTm 1)

abbrev extra := taylorSlack (constantCap c) (stageGrid g) (capLength c)

def largest (T P x : PTm n) : PTm n :=
  firstWindow g (scheduleFloor (constantCap c) (extra g c) T P zero x) x

ipra_subst largest [subst_firstWindow,subst_scheduleFloor]

def finalCost (x : PTm n) : PTm n :=
  num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x)
ipra_subst finalCost [subst_lengthSum,subst_capAt,subst_slackOffset]

def clocks (T P x : PTm n) : Fm PTm n :=
  sourceReady g x ⋏ offsetRoom g x ⋏ le one (scalarAt g.shiftNumerator x) ⋏
  le one (scalarAt g.kernelDenominator x) ⋏ tall g (largest g c T P x) x ⋏
  le (windowLogClock g c T P x) (monus (scalarAt g.logClock x) (scalarAt g.gridClock x)) ⋏
  le (windowKernelClock g c T P (windowBound g x) x) (scalarAt g.kernelClock x) ⋏
  le (finalCost g c x) P

ipra_subst clocks [subst_sourceReady,subst_offsetRoom,subst_scalarAt,subst_tall,subst_largest,
  subst_windowLogClock,subst_windowKernelClock,subst_windowBound,subst_finalCost]

theorem shift (t T P x : PTm n) (ht : Γ ⊢[PRAAx] lt t T) (budget : Γ ⊢[PRAAx] clocks g c T P x) :
    Γ ⊢[PRAAx] windowShift g (stageM g c T P t x) t (succ (stageD g c T P t x)) (stageS g c T P t x) x := by
  unfold clocks at budget
  ipra_rcases budget as ⟨hs,offset,hu,hw,height,hl,hk,hp⟩
  have hv := hs.andE₂.andE₂.andE₁
  have horizon := logarithms g _ _ x (schedule_window_le g (constantCap c) (extra g c) T P (succ t) x ht) height
  have guard := stage_log_guard g c t T P x ht hv horizon hl
  have guards := stage_guards g (constantCap c) (extra g c) T P t x ht (grid g _ x hu height)
  have half := half_bounded_base g _ t x (stageR g c T P t x)
    (stage_half_bounded g (constantCap c) t (stageK g c T P t x) x
      (source_ready_stage g t x hs) guards.andE₂.andE₁ offset)
  have win := stage_window_guards g c t T P x (windowBound g x) ht hu hv hw
    (by unfold windowBound; exact bound_room _ _ (Common.one_le_mul _ _ hu hw))
    (final_large g c P x hp) hl hk
  ipra_rcases win as ⟨node,logClock,kernelClock⟩
  exact window_shift_of_log g _ _ _ _ _ x half guard
    (window_log g _ t _ _ x _ _ (half_log g _ _ _ x half guard) node logClock kernelClock)

/-- Assemble the quadrature inputs at any one stage whose model germ
is available. The phase and truncation budgets are independent of
how the current and next model centers were cleared. -/
theorem inputs_at (μ : PTm 2) (G : PTm 3) (t T P x : PTm n)
    (ht : Γ ⊢[PRAAx] lt t T)
    (budget : Γ ⊢[PRAAx] clocks g c T P x) (room : Γ ⊢[PRAAx] kernelRoom g T x)
    (pos : Γ ⊢[PRAAx] positiveTerms μ (largest g c T P x) x)
    (germ : Γ ⊢[PRAAx] wideGermInputs G (constantCap c) (stageDemand g c)
      t (stageK g c T P t x) x) :
    Γ ⊢[PRAAx] inputs g μ (constantCap c) (capLength c) G t (stageK g c T P t x) x := by
  have shifted := shift g c t T P x ht budget
  unfold clocks at budget
  ipra_rcases budget as ⟨hs,offset,hu,_,height,_,_,hp⟩
  have trunc := slack_guard_of_room (constantCap c) (stageGrid g) (capLength c) t
    (stageK g c T P t x) x (by
      rw [constant_cap_at]
      exact slack_stage_room c (stageGrid g) (capLength c) T P x t ht hp)
  unfold inputs
  ipra_split!
  · exact positive_terms_mono _ _ _ _ (stage_window_le g (constantCap c) (extra g c) T P t x ht) pos
  · exact source_ready_stage g t x hs
  · exact stage_guards g (constantCap c) (extra g c) T P t x ht (grid g _ x hu height)
  · exact offset
  · exact le_trans (mul_le_mul_right _ ht) room
  · exact shifted
  · rw [constant_cap_at]
    exact cap_length_room c x
  · exact germ
  · exact trunc

/-- At each earlier stage the required sign follows from the one
initial window. The sole remaining scheduled hypothesis is on germs. -/
theorem schedule (μ : PTm 2) (G : PTm 3) (T P x : PTm n)
    (budget : Γ ⊢[PRAAx] clocks g c T P x) (room : Γ ⊢[PRAAx] kernelRoom g T x)
    (pos : Γ ⊢[PRAAx] positiveTerms μ (largest g c T P x) x)
    (germs : Γ ⊢[PRAAx] onSchedule T (wideGermInputs G (constantCap c) (stageDemand g c)
      (var 0) (stageK g c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)) (Syn.shift x))) :
    Γ ⊢[PRAAx] onSchedule T (inputs g μ (constantCap c) (capLength c) G
      (var 0) (stageK g c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)) (Syn.shift x)) := by
  unfold onSchedule
  ipra_enter [ht] with [budget,room,pos] using [subst_clocks,subst_kernelRoom,subst_largest,subst_positiveTerms]
  ipra_scope t sh Δ shifting [T,P,x]
  exact inputs_at g c μ G t T' P' x' ht budget room pos (germs.allOpen.wk.impE ht)

#print axioms shift
#print axioms inputs_at
#print axioms schedule

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealClocks
