import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTubeEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReportSeparation

/-! Only the untwisted roots need to be covered for marking. Pointwise
separation of the twisted list follows from the selected prime. The
inverse clearance is added to the spacing budget before choosing any
marks or refining the integration mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 2800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionSingleCover

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ContourJoinTwoLists (refinement_ge)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CutTransferCloseEndpoint (gapDenominator)
open CutTransferCut (HighStageCut)
open CutTransferFinal (rh_of_high_stage_cut)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionClassReport (Report determinant_guards)
open OrdinaryInvolutionContourEndpoint (lengthFloor length_paid)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionTowerContour (Chart chart chart_length)
open OrdinaryInvolutionTubeEndpoint (model high_cut_of_separated)
open PrimeRemainderCenterName (source)
open RHContourSeparation (separated)
open RHContourTowerContext (context)
open RHContourTubeContinuation (degree estimates)
open RHContourTubeMarks (S U horizontal vertical paid)
open RHContourTubeZone (cover)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardEndpoint (cutoff_le_double)
open TwistThetaFixedMargin (margin_positive)
open TwistThetaOrdinarySelectedRow (phaseClock)
open TwistThetaReportClearance (scale)
open TwistThetaReportSeparation (all_nodes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The additional term depends only on the report and selected
prime. It is independent of both later split stages. -/
def budget (c : Chart n) (m : PTm n) := m+scale modulus c.d c.J c.r.C

theorem selected_separation (c : Chart n) (m W : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hW : Γ ⊢[PRAAx] le (length W) m)
    (late : Γ ⊢[PRAAx] le c.r.split c.k) (ok : Γ ⊢[PRAAx] c.r.selected) :
    let M := budget c m
    Γ ⊢[PRAAx] separated c.J (S c.T M) (RHContourTubeMarks.X c.J c.T M W) (U c.J c.T M W) c.Rt := by
  intro M
  let s := S c.T M
  let x := RHContourTubeMarks.X c.J c.T M W
  let u := U c.J c.T M W
  have hM : Γ ⊢[PRAAx] le (length W) M := le_trans hW (le_add_right _ _)
  have hE := (paid c.J c.T M W hT).andE₁
  have fits : Γ ⊢[PRAAx] le (succ M) s :=
    le_congr (.eqRefl _) (mul_comm _ _) (refinement_ge _ _ hE)
  have cost : Γ ⊢[PRAAx] le (scale modulus c.d c.J c.r.C) s :=
    le_trans (le_add_left _ _) (le_trans (le_succ_self _) fits)
  have hS := le_trans (Common.one_le_succ _) fits
  have len : Γ ⊢[PRAAx] le one c.r.L :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ Common.one_le_two hT)
  have wide : Γ ⊢[PRAAx] le (c.J+num 5) (c.J+num 12) := by ipra_le!
  ipra_rcases horizontal c.J c.T M W hT hM as ⟨_,_,_,_,inside⟩
  have high := (vertical c.J c.T M W hT hM).andE₂
  have phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock c.r.C)) (succ c.r.ks) :=
    le_trans (le_add_left _ _) (le_succ_self _)
  unfold Report.selected at ok
  ipra_rcases ok as ⟨inRange,candidate,passes⟩
  have src := (determinant_guards c.d c.r.data candidate).andE₁
  unfold source at src
  ipra_rcases src as ⟨hm,prime,odd,cop⟩
  have hd := mul_le_mul_left modulus inRange
  have hQ := le_trans (Common.one_le_mul _ _ hm (le_trans Common.one_le_two prime.andE₁)) hd
  exact all_nodes modulus c.d c.r.Q c.J c.r.L c.r.H c.r.C c.r.ks c.k s x u prime odd hm cop
    hQ len hd (margin_positive modulus c.r.U c.r.h) wide late phase hS inside high cost passes

structure Inputs (y : PTm 1) where
  L : PTm 1
  k : PTm 2
  m : PTm 2
  W : PTm 2
  K : PTm 2
  κ : PTm 2
  B : PTm 2
  Pw : PTm 2
  lengthPaid : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L
  late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k
  selected : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.selected
  short : context unitContext cutoff y L ⊢[PRAAx] le (length W) m
  untwisted : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] cover c.J (S c.T (budget c m)) W c.Ru
  table : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] length Pw ≐ succ (degree (model c (budget c m) W K κ Pw) B)
  analytic : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] estimates (model c (budget c m) W K κ Pw) B

theorem high_cut (y : PTm 1) (a : Inputs y) (hy : unitContext ⊢[PRAAx] le (num 100) y) :
    HighStageCut unitContext cutoff y one (reportSplitStage one (reportJT one y) a.L) (num 15)
      (gapDenominator (reportLT cutoff)) := by
  let c := chart cutoff y a.L a.k
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  have hT := chart_length cutoff y a.L a.k hn
  exact high_cut_of_separated y a.L a.k (budget c a.m) a.W a.K a.κ a.B a.Pw hy a.lengthPaid a.late
    a.selected (le_trans a.short (le_add_right _ _)) a.untwisted
    (selected_separation c a.m a.W hT a.short a.late a.selected) a.table a.analytic

theorem rh_of_selected_and_single_cover (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  exact rh_of_high_stage_cut a.L b.L (length_paid _ _ _ a.lengthPaid) (length_paid _ _ _ b.lengthPaid)
    (high_cut _ a hn) (high_cut _ b (le_trans hn cutoff_le_double))

#print axioms selected_separation
#print axioms high_cut
#print axioms rh_of_selected_and_single_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionSingleCover
