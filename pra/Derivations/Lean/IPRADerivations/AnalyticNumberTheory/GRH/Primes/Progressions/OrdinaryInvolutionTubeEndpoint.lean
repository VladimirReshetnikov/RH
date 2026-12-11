import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionContourEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTubeContradiction

/-! Ordinary RH with continuation scale fixed by a bound on the
number of roots in an enlarged box. The two original lists are used
unchanged in both the count and the reference transform. A shorter
cover W is needed only to mark the sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 2800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionTubeEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CutTransferCloseEndpoint (gapDenominator gap_denominator_positive)
open CutTransferCloseSize (gap_small)
open CutTransferCut (HighStageCut)
open CutTransferFinal (rh_of_high_stage_cut)
open FarRightLinks (natural_inverse natural_lower)
open FarRightSums (untwistedRoots)
open GeneratedExponentTables (count)
open HighStageRootsCut (high_stage_cut_of_left)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionClassContour (selected_empty)
open OrdinaryInvolutionContourEndpoint (lengthFloor length_paid)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionTowerContour (Chart chart chart_length)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RetainedRectangleRootSelection (crossingCount)
open RHContourAppend (count_le_append_right)
open RHContourPrincipalCut (subst_crossingCount)
open RHContourTowerContext (context count_in_context)
open RHContourTubeContinuation (degree estimates)
open RHContourSeparation (separated of_guarded)
open RHContourTubeContradiction (window of_one_cover)
open RHContourTubeMarks (S U scale horizontal vertical of_cover)
open RHContourTubeZone (cover)
open RHEndpointUnit (cutoff unitContext)
open RHLevelTowerChain (towerLevel tower_level_eq)
open RHRootGuardEndpoint (cutoff_le_double)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def model (c : Chart n) (M W K κ Pw : PTm n) :=
  window c.J c.T M W c.Ru c.Rt K κ (naturalPoint (succ (count modulus))) Pw

theorem of_separated (c : Chart n) (M W K κ Pw B : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hW : Γ ⊢[PRAAx] le (length W) M)
    (late : Γ ⊢[PRAAx] le c.r.split c.k) (ok : Γ ⊢[PRAAx] c.r.selected)
    (cu : Γ ⊢[PRAAx] cover c.J (S c.T M) W c.Ru)
    (st : Γ ⊢[PRAAx] separated c.J (S c.T M) (RHContourTubeMarks.X c.J c.T M W)
      (U c.J c.T M W) c.Rt)
    (table : Γ ⊢[PRAAx] length Pw ≐ succ (degree (model c M W K κ Pw) B))
    (analytic : Γ ⊢[PRAAx] estimates (model c M W K κ Pw) B)
    (pos : Γ ⊢[PRAAx] le one (crossingCount c.J (S c.T M) (RHContourTubeMarks.X c.J c.T M W) (U c.J c.T M W)
      (principalRoots towerLevel c.J c.L))) :
    Γ ⊢[PRAAx] Fm.bot := by
  let s := S c.T M
  let x := RHContourTubeMarks.X c.J c.T M W
  let u := U c.J c.T M W
  have hS : Γ ⊢[PRAAx] le one s := le_trans (by ipra_pos) (scale c.T M hT)
  have len : Γ ⊢[PRAAx] le one c.r.L :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ Common.one_le_two hT)
  have wide : Γ ⊢[PRAAx] le (c.J+num 5) (c.J+num 12) := by ipra_le!
  ipra_rcases horizontal c.J c.T M W hT hW as ⟨_,_,_,_,inside⟩
  have high := (vertical c.J c.T M W hT hW).andE₂
  have none := selected_empty c.r c.k s x u (le_add_left _ _) len wide ok late hS inside high
  have eq : Γ ⊢[PRAAx] (towerLevel : PTm n) ≐ modulus := tower_level_eq
  have p : Γ ⊢[PRAAx] le one (crossingCount c.J s x u (principalRoots modulus c.J c.L)) := by
    ipra_transport pos with [eq] using [s,x,u,subst_crossingCount,subst_principalRoots]
  have countU := le_trans p (count_le_append_right c.J s x u (untwistedRoots modulus c.J c.k) _)
  exact of_one_cover c.J c.T M W c.Ru c.Rt K κ (naturalPoint (succ (count modulus))) Pw B
    hT hW cu none.andE₂ st (natural_inverse _) (natural_lower _) table analytic countU none.andE₁

theorem contradiction (c : Chart n) (M W K κ Pw B : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hW : Γ ⊢[PRAAx] le (length W) M)
    (late : Γ ⊢[PRAAx] le c.r.split c.k) (ok : Γ ⊢[PRAAx] c.r.selected)
    (cu : Γ ⊢[PRAAx] cover c.J (S c.T M) W c.Ru)
    (ct : Γ ⊢[PRAAx] cover c.J (S c.T M) W c.Rt)
    (table : Γ ⊢[PRAAx] length Pw ≐ succ (degree (model c M W K κ Pw) B))
    (analytic : Γ ⊢[PRAAx] estimates (model c M W K κ Pw) B)
    (pos : Γ ⊢[PRAAx] le one (crossingCount c.J (S c.T M) (RHContourTubeMarks.X c.J c.T M W) (U c.J c.T M W)
      (principalRoots towerLevel c.J c.L))) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hS : Γ ⊢[PRAAx] le one (S c.T M) := le_trans (by ipra_pos) (scale c.T M hT)
  exact of_separated c M W K κ Pw B hT hW late ok cu
    (of_guarded _ _ _ _ _ hS (of_cover _ _ _ _ _ hT hW ct)) table analytic pos

structure Inputs (y : PTm 1) where
  L : PTm 1
  k : PTm 2
  M : PTm 2
  W : PTm 2
  K : PTm 2
  κ : PTm 2
  B : PTm 2
  Pw : PTm 2
  lengthPaid : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L
  late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k
  selected : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.selected
  short : context unitContext cutoff y L ⊢[PRAAx] le (length W) M
  untwisted : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] cover c.J (S c.T M) W c.Ru
  twisted : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] cover c.J (S c.T M) W c.Rt
  table : context unitContext cutoff y L ⊢[PRAAx] length Pw ≐
    succ (degree (model (chart cutoff y L k) M W K κ Pw) B)
  analytic : context unitContext cutoff y L ⊢[PRAAx]
    estimates (model (chart cutoff y L k) M W K κ Pw) B

theorem high_cut_of_separated (y L : PTm 1) (k M W K κ B Pw : PTm 2)
    (hy : unitContext ⊢[PRAAx] le (num 100) y)
    (lengthPaid : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L)
    (late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k)
    (selected : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.selected)
    (short : context unitContext cutoff y L ⊢[PRAAx] le (length W) M)
    (untwisted : let c := chart cutoff y L k
      context unitContext cutoff y L ⊢[PRAAx] cover c.J (S c.T M) W c.Ru)
    (twisted : let c := chart cutoff y L k
      context unitContext cutoff y L ⊢[PRAAx] separated c.J (S c.T M) (RHContourTubeMarks.X c.J c.T M W)
        (U c.J c.T M W) c.Rt)
    (table : context unitContext cutoff y L ⊢[PRAAx] length Pw ≐
      succ (degree (model (chart cutoff y L k) M W K κ Pw) B))
    (analytic : context unitContext cutoff y L ⊢[PRAAx]
      estimates (model (chart cutoff y L k) M W K κ Pw) B) :
    HighStageCut unitContext cutoff y one (reportSplitStage one (reportJT one y) L) (num 15)
      (gapDenominator (reportLT cutoff)) := by
  let c := chart cutoff y L k
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  have ht := report_length_paid cutoff hn
  have hL := le_trans ht (length_paid cutoff y L lengthPaid)
  have gap : unitContext ⊢[PRAAx] le ((num 16*reportLT cutoff)*num 15) (gapDenominator (reportLT cutoff)) := by
    ipra_le! with [gap_small _ ht,ht] using [gapDenominator]
  refine high_stage_cut_of_left cutoff y one L _ _ hn (le_refl _) hL (gap_denominator_positive _) gap ?_
  have hT := chart_length cutoff y L k hn
  ipra_rcases horizontal c.J c.T M W hT short as ⟨_,_,_,left,_⟩
  have low := (vertical c.J c.T M W hT short).andE₁
  have pos := count_in_context cutoff y L _ _ _ hn hy lengthPaid left low
  exact of_separated c M W K κ Pw B hT short late selected
    untwisted twisted table analytic pos

theorem high_cut (y : PTm 1) (a : Inputs y) (hy : unitContext ⊢[PRAAx] le (num 100) y) :
    HighStageCut unitContext cutoff y one (reportSplitStage one (reportJT one y) a.L) (num 15)
      (gapDenominator (reportLT cutoff)) := by
  let c := chart cutoff y a.L a.k
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  have hT := chart_length cutoff y a.L a.k hn
  have hS : context unitContext cutoff y a.L ⊢[PRAAx] le one (S c.T a.M) :=
    le_trans (by ipra_pos) (scale c.T a.M hT)
  exact high_cut_of_separated y a.L a.k a.M a.W a.K a.κ a.B a.Pw hy a.lengthPaid a.late
    a.selected a.short a.untwisted
    (of_guarded _ _ _ _ _ hS (of_cover _ _ _ _ _ hT a.short a.twisted)) a.table a.analytic

theorem rh_of_selected_and_tubes (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  exact rh_of_high_stage_cut a.L b.L (length_paid _ _ _ a.lengthPaid) (length_paid _ _ _ b.lengthPaid)
    (high_cut _ a hn) (high_cut _ b (le_trans hn cutoff_le_double))

#print axioms of_separated
#print axioms high_cut_of_separated
#print axioms contradiction
#print axioms high_cut
#print axioms rh_of_selected_and_tubes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionTubeEndpoint
