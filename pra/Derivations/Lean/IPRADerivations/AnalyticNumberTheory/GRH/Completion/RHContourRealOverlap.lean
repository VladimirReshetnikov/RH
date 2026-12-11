import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MomentCapsStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealWeights

/-! Overlap for successive real Mellin windows. Positivity is needed
only for the fixed shares and the logarithmic arguments. In particular,
there is no near-row assumption about the prime remainder here. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealOverlap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ActualScheduleClock (degreeProgram demand tail)
open ActualScheduleFamily (stageGrid)
open ActualScheduleWindow (gridGuards windowProgram window_guard)
open ChartRecentringGuard (capAt)
open FinitePolePilotChain (diskCap)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTail (positive_terms_mono)
open FinitePolePilotTransfer (coefficientRows chartOverlap)
open GaussianCoefficientNameBounds (unit)
open GaussianPositiveRealArithmetic (positiveTerms positive_multiply)
open KernelExpWeights (windowShift)
open KernelNodesReduction (argumentsAgree nodeKernelRecentring coefficients_of_nodes)
open NodeArgumentsHarmonic (offsetRoom stage_half_bounded)
open NodeArgumentsReduction (recentring_of_exp radius_positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid sourceReady argumentBody argument_body_at subst_sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open RHContourRealWeights (body positive_rows all_steps)
open SlackScheduleProgram (taylorSlack taylorRadius nodePrecision degree_gap)
open SlackScheduleStage (kernelUnsaturated)
open WideCapAssembly (wideGermInputs)
open WideCapCoefficients (high_caps disk_circle)
open WideCapOverlap (truncationGuard chartRecentring stage_overlap schedule_orders)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem argument_sign (g : Grid) (N y : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g y) :
    Γ ⊢[PRAAx] positiveTerms (argumentBody g) N y := by
  unfold positiveTerms
  ipra_enter [_hi] with [hs] using [subst_sourceReady]
  rw [argument_body_at]
  exact positive_multiply _ _
    (GaussianPositiveExponentialTermBound.actual_positive_fraction _ _ hs.andE₂.andE₂.andE₁)
    (PrimeRemainderDyadicLaplaceLogNode.log_positive _ _ _ _)

theorem recentre (W V : PTm 2) (M N d d' y y' C B p k L : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hd : Γ ⊢[PRAAx] le d' d)
    (hw : Γ ⊢[PRAAx] positiveTerms W N y) (ha : Γ ⊢[PRAAx] positiveTerms V N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (wide : Γ ⊢[PRAAx] diskCap C (num 32) one B one)
    (obs : Γ ⊢[PRAAx] coefficientRows W V N d y C p)
    (h4 : Γ ⊢[PRAAx] le (num 4*d) p) (room : Γ ⊢[PRAAx] le (succ B) (unit L))
    (agree : Γ ⊢[PRAAx] argumentsAgree V M y y')
    (nodes : Γ ⊢[PRAAx] nodeKernelRecentring W V M d d' y y' (succ (k+two)+succ d'+L)) :
    Γ ⊢[PRAAx] chartRecentring W V M d d' y y' k := by
  have high := high_caps W V M N d y C B p hMN hw ha hC hcan (disk_circle _ _ _ wide) obs h4
  have caps := MomentCapsStage.caps_of_high _ _ _ _ _ _ _ _ high hd room
  have coeff := coefficients_of_nodes W V M d d' y y' _ L
    (positive_terms_mono _ _ _ _ hMN hw) (positive_terms_mono _ _ _ _ hMN ha) agree caps nodes
  exact ChartRecentringHead.recentring_of_kernel _ _ _ _ _ _ _ _ hd
    (ChartRecentringCoefficients.kernel_of_coefficients _ _ _ _ _ _ _ _ coeff)

theorem scheduled_overlap (g : Grid) (μ cap : PTm 2) (ℓ : PTm 1) (G : PTm 3) (t k x : PTm n) :
    let h := stageGrid g
    let W := body g μ
    let V := argumentBody h
    let extra := taylorSlack cap h ℓ
    let p := ap3 (demand cap extra) t k x
    let d := inst3 degreeProgram t p x
    let d' := inst3 degreeProgram (succ t) k x
    let N := inst3 (windowProgram h cap) t p x
    let M := inst3 (windowProgram h cap) (succ t) k x
    (Γ ⊢[PRAAx] positiveTerms μ N x) →
    (Γ ⊢[PRAAx] sourceReady h (pairT t x)) →
    (Γ ⊢[PRAAx] gridGuards h (num 32*tail cap t k x) t x) →
    (Γ ⊢[PRAAx] offsetRoom g x) →
    (Γ ⊢[PRAAx] kernelUnsaturated g t x) →
    (Γ ⊢[PRAAx] windowShift g M t (succ d) (succ (nodePrecision ℓ k d' x)) x) →
    (Γ ⊢[PRAAx] le (succ (inst2 cap t x)) (unit (capAt ℓ x))) →
    (Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x) →
    (Γ ⊢[PRAAx] truncationGuard d d' (inst2 cap t x) k) →
    (Γ ⊢[PRAAx] stageObservation W V (windowProgram h cap) degreeProgram G t p x) →
    (Γ ⊢[PRAAx] chartOverlap (buffer W V d' M (pairT (succ t) x)) (buffer W V d M (pairT t x)) (k+two)) := by
  intro h W V extra p d d' N M pos hs guards offset unsat shift room germs trunc obs
  have hMN := window_guard (Γ := Γ) h cap extra t k x
  have hw := positive_rows g μ N t x pos
  have ha := argument_sign h N _ hs
  have exp := all_steps g μ M t _ _ x (positive_terms_mono _ _ _ _ hMN pos) unsat shift
  have nodes := recentring_of_exp W V M d d' _ _ _ (taylorRadius cap h t k x)
    (positive_terms_mono _ _ _ _ hMN hw) (positive_terms_mono _ _ _ _ hMN ha)
    (stage_half_bounded g cap t k x hs guards.andE₂.andE₁ offset) (radius_positive cap h t k x)
    (degree_gap cap h ℓ t k x) exp
  have hd := ChartRecentringAssembly.degree_order (Γ := Γ) cap extra t k x
  have orders := schedule_orders (Γ := Γ) cap extra t k x
  ipra_rcases orders as ⟨hi,h8,h4,h5⟩
  unfold wideGermInputs at germs
  ipra_rcases germs as ⟨len,can,wide,_⟩
  exact stage_overlap W V M N d d' _ _ _ _ _ p k hMN hw ha len can wide obs hi h8 h4 h5 trunc
    (recentre W V M N d d' _ _ _ _ p k (capAt ℓ x) hMN hd hw ha len can wide obs h4 room
      (KernelNodesStage.stage_arguments_agree g M t x) nodes)

#print axioms scheduled_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealOverlap
