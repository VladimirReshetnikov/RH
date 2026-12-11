import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTowerContour
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourModelBound

/-! Ordinary RH from the primitive character reports and an upper bound
for the exact determinant model around the marked rectangle at the two
cutoffs. The reports and the upper bound remain explicit hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 2100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionContourEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CutTransferCloseEndpoint (gapDenominator gap_denominator_positive)
open CutTransferCloseSize (gap_small)
open CutTransferCut (HighStageCut)
open CutTransferFinal (rh_of_high_stage_cut)
open GaussianRationalMetric (bounded)
open HighStageRootsCut (high_stage_cut_of_left)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionTowerContour (Chart chart at_high_stage_selected selected_at_high_stage)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RHContourModelBound (meshFloor model excludes_five)
open RHContourTowerContext (context)
open RHContourTowerCount (minimumLength)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardEndpoint (cutoff_le_double)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minimumMesh (c : Chart n) := meshFloor c.J c.S c.U (c.J+num 5) c.Ru c.Rt

def small (c : Chart n) (F : PTm n) : Fm PTm n :=
  bounded (model c.J c.S c.X c.U c.Ru c.Rt F) (num 5) one

/-- The count side alone forbids a model integral of norm at most five. -/
theorem large (c : Chart n) (F : PTm n) (facts : Γ ⊢[PRAAx] c.facts)
    (mesh : Γ ⊢[PRAAx] le (minimumMesh c) F) :
    Γ ⊢[PRAAx] neg (small c F) := by
  unfold Chart.facts at facts
  ipra_rcases facts as ⟨_,_,_,_,hS,hX,_,hU,offU,offT,counts⟩
  exact excludes_five _ _ _ _ _ _ _ _ hS (by ipra_le! with [hX,hS]) hU
    offU offT counts.andE₂.andE₂ mesh

def lengthFloor (N y : PTm n) := minimumLength (reportJT one y) (num 16*reportLT N)

theorem length_paid (N y L : PTm n) (length : Γ ⊢[PRAAx] le (lengthFloor N y) L) :
    Γ ⊢[PRAAx] le (reportLT N) L := by
  have h : Γ ⊢[PRAAx] le (num 16*reportLT N) L :=
    le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) length
  exact le_trans (by ipra_le!) h

/-- Recover the precise high-stage cut, including the part to the
right of two, from the two analytic inputs at this cutoff. -/
theorem high_cut_selected (N y L : PTm n) (k F : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (length : Γ ⊢[PRAAx] le (lengthFloor N y) L)
    (late : context Γ N y L ⊢[PRAAx] le (chart N y L k).r.split k)
    (mesh : context Γ N y L ⊢[PRAAx] le (minimumMesh (chart N y L k)) F)
    (ok : context Γ N y L ⊢[PRAAx] (chart N y L k).r.selected)
    (upper : context Γ N y L ⊢[PRAAx] small (chart N y L k) F) :
    HighStageCut Γ N y one (reportSplitStage one (reportJT one y) L) (num 15)
      (gapDenominator (reportLT N)) := by
  have hT := report_length_paid N hN
  have hL := le_trans hT (length_paid N y L length)
  have gap : Γ ⊢[PRAAx] le ((num 16*reportLT N)*num 15) (gapDenominator (reportLT N)) := by
    ipra_le! with [gap_small _ hT,hT] using [gapDenominator]
  exact high_stage_cut_of_left N y one L _ _ hN (le_refl one) hL (gap_denominator_positive _) gap
    ((large _ F (at_high_stage_selected N y L k hN hy length late ok) mesh).impE upper)

theorem high_cut (re im g m : PTm 2) (N y L : PTm n) (k s z x F : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (length : Γ ⊢[PRAAx] le (lengthFloor N y) L)
    (late : context Γ N y L ⊢[PRAAx] le (chart N y L k).r.split k)
    (mesh : context Γ N y L ⊢[PRAAx] le (minimumMesh (chart N y L k)) F)
    (reports : context Γ N y L ⊢[PRAAx] (chart N y L k).r.reports re im g m s z x)
    (upper : context Γ N y L ⊢[PRAAx] small (chart N y L k) F) :
    HighStageCut Γ N y one (reportSplitStage one (reportJT one y) L) (num 15)
      (gapDenominator (reportLT N)) :=
  high_cut_selected N y L k F hN hy length late mesh
    (selected_at_high_stage re im g m N y L k s z x hN reports) upper

/-- Stage and mesh choices can be made independently at the two cutoffs.
The principal length is chosen before introducing the root index. -/
structure Schedule (y : PTm 1) where
  L : PTm 1
  k : PTm 2
  F : PTm 2
  length : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L
  late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k
  mesh : context unitContext cutoff y L ⊢[PRAAx] le (minimumMesh (chart cutoff y L k)) F

/-- A schedule with optional extra length, split stages and mesh steps.
The prime search and its required split floor are independent of k. -/
def schedule (y lengthExtra : PTm 1) (splitExtra meshExtra : PTm 2) : Schedule y :=
  let L := lengthFloor cutoff y+lengthExtra
  let k := (chart cutoff y L zero).r.split+splitExtra
  let F := minimumMesh (chart cutoff y L k)+meshExtra
  ⟨L,k,F,le_add_right _ _,le_add_right _ _,le_add_right _ _⟩

/-- A candidate that passed the actual net test and a bound on
the corresponding determinant model suffice at each cutoff. -/
structure SelectedInputs (y : PTm 1) extends Schedule y where
  selected : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.selected
  upper : context unitContext cutoff y L ⊢[PRAAx] small (chart cutoff y L k) F

private theorem cutoff_cut (y : PTm 1) (a : SelectedInputs y) (hy : unitContext ⊢[PRAAx] le (num 100) y) :
    HighStageCut unitContext cutoff y one (reportSplitStage one (reportJT one y) a.L) (num 15)
      (gapDenominator (reportLT cutoff)) :=
  high_cut_selected cutoff y a.L a.k a.F (le_add_left _ _) hy
    a.length a.late a.mesh a.selected a.upper

/-- The two-cutoff reduction. It does not supply the selected prime
or prove the upper bound on the rectangular sum of the model. -/
theorem rh_of_selected_and_contours (a : SelectedInputs cutoff) (b : SelectedInputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  exact rh_of_high_stage_cut a.L b.L (length_paid _ _ _ a.length) (length_paid _ _ _ b.length)
    (cutoff_cut _ a hn) (cutoff_cut _ b (le_trans hn cutoff_le_double))

/-- The two remaining analytic derivations at a chosen schedule. -/
structure Inputs (y : PTm 1) extends Schedule y where
  re : PTm 2
  im : PTm 2
  g : PTm 2
  m : PTm 2
  s : PTm 2
  z : PTm 2
  x : PTm 2
  reports : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.reports re im g m s z x
  upper : context unitContext cutoff y L ⊢[PRAAx] small (chart cutoff y L k) F

def Inputs.toSelectedInputs {y : PTm 1} (a : Inputs y) : SelectedInputs y :=
  ⟨a.toSchedule,selected_at_high_stage a.re a.im a.g a.m cutoff y a.L a.k a.s a.z a.x
    (le_add_left _ _) a.reports,a.upper⟩

theorem rh_of_reports_and_contours (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_selected_and_contours a.toSelectedInputs b.toSelectedInputs

#print axioms high_cut_selected
#print axioms rh_of_selected_and_contours
#print axioms large
#print axioms high_cut
#print axioms rh_of_reports_and_contours

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionContourEndpoint
