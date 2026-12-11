import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealOverlap

/-! Propagate coefficient observations for the real majorant along
the backward demand schedule. The current observation is available
when deriving the moment bounds used in the overlap step. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealStep

open_ipra
open LeanProofs.IPRA.Analysis
open ActualLaplaceFloor (argument_floor)
open ActualLaplaceIteration (excess excess_at five_payment monus_payment)
open ActualLaplaceStep (stepClock stepTail)
open ActualScheduleAssembly (germInputs onSchedule scheduledDemand initialDemand)
open ActualScheduleClock (degreeProgram demand tail capProgram cap_at payment_guard precision_guard degree_guard)
open ActualScheduleFamily (stageGrid)
open ActualScheduleOnSchedule (scheduleStep transfer_on_schedule)
open ActualScheduleWindow (gridGuards windowProgram window_guard scheduled_far_node)
open ChartRecentringGuard (capAt)
open FinitePolePilotIteration (stageBody localInputs stageObservation stage_step obsCode obs_correct)
open FinitePolePilotTail (positive_terms_mono)
open FinitePolePilotTransfer (chartOverlap)
open GaussianCoefficientNameBounds (unit)
open GaussianPositiveRealArithmetic (positiveTerms)
open KernelExpWeights (windowShift)
open NodeArgumentsHarmonic (offsetRoom)
open PrimeRemainderDyadicLaplaceQuadrature (Grid sourceReady argumentBody)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open RHContourRealOverlap (argument_sign scheduled_overlap)
open RHContourRealWeights (body positive_rows)
open SlackScheduleProgram (taylorSlack nodePrecision)
open SlackScheduleStage (kernelUnsaturated)
open WideCapAssembly (wideGermInputs germ_inputs)
open WideCapOverlap (truncationGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The far-node estimate is independent of the chosen weights. -/
theorem step_data (g : Grid) (W cap : PTm 2) (extra G : PTm 3) (t k x : PTm n) :
    let V := argumentBody g
    let D := demand cap extra
    let p := ap3 D t k x
    let Nw := windowProgram g cap
    let M := inst3 Nw (succ t) k x
    let d := inst3 degreeProgram t p x
    let d' := inst3 degreeProgram (succ t) k x
    (Γ ⊢[PRAAx] positiveTerms W (inst3 Nw t p x) (pairT t x)) →
    (Γ ⊢[PRAAx] sourceReady g (pairT t x)) →
    (Γ ⊢[PRAAx] gridGuards g (num 32*tail cap t k x) t x) →
    (Γ ⊢[PRAAx] germInputs degreeProgram G (capProgram cap) D t k x) →
    (Γ ⊢[PRAAx] chartOverlap (buffer W V d' M (pairT (succ t) x)) (buffer W V d M (pairT t x)) (k+two)) →
    (Γ ⊢[PRAAx] stageBody W V Nw degreeProgram G (capProgram cap) (excess Nw D) D t k x) := by
  intro V D p Nw M d d' hw hs guards germs overlap
  let N := inst3 Nw t p x
  let B := inst3 (capProgram cap) t p x
  have win := eq_add_of_le (window_guard (Γ := Γ) g cap extra t k x)
  have leN : Γ ⊢[PRAAx] le (M+monus N M) N := le_of_eq_add (d := zero) (win.eqTrans (add_zero _).eqSymm)
  have five := five_payment (Γ := Γ) (succ d) p (payment_guard cap extra t k x)
  unfold germInputs at germs
  ipra_rcases germs as ⟨len,can,disk,len',model⟩
  unfold stageBody
  rw [excess_at]
  refine .andI win ?_
  unfold localInputs
  ipra_split!
  · exact positive_terms_mono _ _ _ _ leN hw
  · exact argument_sign g _ _ hs
  · exact len
  · exact can
  · exact disk
  · exact len'
  · exact overlap
  · exact model
  · exact five.andE₁
  · refine argument_floor g M _ _ (num 32*stepTail B (k+two)) hs ?_
    dsimp only [B]
    rw [cap_at]
    exact scheduled_far_node g cap t k x hs guards
  · exact degree_guard cap extra t k x
  · exact five.andE₂
  · exact (monus_payment (succ (stepClock B (k+two))) (succ d) p (precision_guard cap extra t k x)).andE₂

variable (g : Grid) (μ cap : PTm 2) (ℓ : PTm 1) (G : PTm 3)

def inputs (t k x : PTm n) : Fm PTm n :=
  let h := stageGrid g
  let D := demand cap (taylorSlack cap h ℓ)
  let p := ap3 D t k x
  let d := inst3 degreeProgram t p x
  let d' := inst3 degreeProgram (succ t) k x
  let M := inst3 (windowProgram h cap) (succ t) k x
  positiveTerms μ (inst3 (windowProgram h cap) t p x) x ⋏
  sourceReady h (pairT t x) ⋏ gridGuards h (num 32*tail cap t k x) t x ⋏
  offsetRoom g x ⋏ kernelUnsaturated g t x ⋏
  windowShift g M t (succ d) (succ (nodePrecision ℓ k d' x)) x ⋏
  le (succ (inst2 cap t x)) (unit (capAt ℓ x)) ⋏
  wideGermInputs G cap D t k x ⋏ truncationGuard d d' (inst2 cap t x) k

theorem advance (t k x : PTm n) :
    let h := stageGrid g
    let W := body g μ
    let V := argumentBody h
    let extra := taylorSlack cap h ℓ
    let Nw := windowProgram h cap
    (Γ ⊢[PRAAx] inputs g μ cap ℓ G t k x) →
    (Γ ⊢[PRAAx] stageObservation W V Nw degreeProgram G t (ap3 (demand cap extra) t k x) x) →
    (Γ ⊢[PRAAx] stageObservation W V Nw degreeProgram G (succ t) k x) := by
  intro h W V extra Nw data obs
  unfold inputs at data
  ipra_rcases data as ⟨pos,hs,guards,offset,unsat,shift,room,germs,trunc⟩
  have overlap := scheduled_overlap g μ cap ℓ G t k x pos hs guards offset unsat shift room germs trunc obs
  exact stage_step W V Nw degreeProgram G (capProgram cap) (excess Nw (demand cap extra))
    (demand cap extra) t k x (step_data h W cap extra G t k x (positive_rows g μ _ t x pos)
      hs guards (germ_inputs G cap extra t k x germs) overlap) obs

theorem iterate (T P x : PTm n) :
    let h := stageGrid g
    let W := body g μ
    let V := argumentBody h
    let extra := taylorSlack cap h ℓ
    let Nw := windowProgram h cap
    (Γ ⊢[PRAAx] onSchedule T (inputs g μ cap ℓ G (var 0) (scheduledDemand cap extra T P x) (Syn.shift x))) →
    (Γ ⊢[PRAAx] stageObservation W V Nw degreeProgram G zero (initialDemand cap extra T P x) x) →
    (Γ ⊢[PRAAx] stageObservation W V Nw degreeProgram G T P x) := by
  intro h W V extra Nw data base
  refine (obs_correct W V Nw degreeProgram G T P x).iffMp
    (transfer_on_schedule (obsCode W V Nw degreeProgram G) (demand cap extra) T P x
      ((obs_correct W V Nw degreeProgram G _ _ _).iffMpr base) ?_)
  unfold scheduleStep
  ipra_enter [ht,obs]
  exact (obs_correct W V Nw degreeProgram G _ _ _).iffMpr
    (advance g μ cap ℓ G (var 0) (scheduledDemand cap extra T P x) (Syn.shift x)
      (data.allOpen.wk.wk.impE ht) ((obs_correct W V Nw degreeProgram G _ _ _).iffMp obs))

#print axioms iterate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealStep
