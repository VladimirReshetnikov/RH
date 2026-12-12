import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMellinTable
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionUnitEndpoint

/-! The two remaining local analytic estimates are about the explicit
Mellin polynomial and its values on the right disk. All inputs live
in the original context with one free variable. -/

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 2800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionMellinEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open AgreementChainModel (centreApart)
open RHContourShiftClearance (right_clearance)
open RHContourShiftedSeed (rightCentre)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CutTransferCloseEndpoint (gapDenominator)
open CutTransferCut (HighStageCut)
open CutTransferFinal (rh_of_high_stage_cut)
open FarRightLinks (natural_inverse)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionCompactEndpoint (list total short)
open OrdinaryInvolutionContourEndpoint (length_paid)
open OrdinaryInvolutionFixedScale (compact_count)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionMellinTable (table table_length estimates)
open OrdinaryInvolutionSchedule (Plan)
open OrdinaryInvolutionShiftEndpoint (analytic)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourCompactCount (bound)
open RHContourTubeMarks (C E horizontal vertical paid)
open RHContourWindowWeight (cost)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardEndpoint (cutoff_le_double)
open StandardGaussianFiniteFolds (naturalPoint)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Rule (n : ℕ) where
  g : Grid
  K : PTm n
  κ : PTm n
  B : PTm n
  R : PTm n
  size : PTm n
  x : PTm n
  p : PTm n

namespace Rule

variable (r : Rule n) (N y : PTm n)

def plan : Plan n :=
  let J := reportJT one y
  let f := naturalPoint (succ (count modulus))
  ⟨N,y,r.K,r.κ,r.B*cost J (J+num 5) f (chartOrigin J),r.R⟩

def window := (r.plan N y).model zero
def polynomial := table r.g (r.window N y) r.size r.x r.p r.B
def regular := RHContourShiftContinuation.regular (r.window N y) (r.plan N y).B
def covers := OrdinaryInvolutionMellinTable.covers r.g (r.window N y) r.size r.x r.p r.B
def samples := OrdinaryInvolutionMellinTable.samples r.g (r.window N y) r.size r.x r.p r.B

/-- The scheduled split supplies both the contour geometry and
the clearance needed to round points inside the right disk. -/
theorem geometry (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let w := r.window N y
    Γ ⊢[PRAAx] le one w.E ⋏ le w.E w.S ⋏ le w.C w.E ⋏ le (w.S*(w.C+one)) (w.X*w.E) ⋏
      le w.X (two*w.S) ⋏ le w.U (w.S*w.H) ⋏
      centreApart w.rb w.Ru w.Rt (rightCentre w.J w.S) one w.S := by
  intro w
  let a := r.plan N y
  let c := a.chart
  let M := total c (bound modulus c.J)
  have hT : Γ ⊢[PRAAx] le one c.T :=
    Common.one_le_mul _ _ (by ipra_pos) (le_trans (by ipra_pos) (report_length_paid N hN))
  have h8 : Γ ⊢[PRAAx] le (num 8) c.L :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) a.length_paid
  have hW : Γ ⊢[PRAAx] le (length (list c)) M :=
    le_trans (short c _ (compact_count c h8 a.late)) (le_add_right _ _)
  ipra_rcases paid c.J c.T M (list c) hT as ⟨hE,hES,left⟩
  have right : Γ ⊢[PRAAx] le (num 4*w.X) (num 3*w.S) := (horizontal c.J c.T M (list c) hT hW).andE₂.andE₂.andE₁
  have hX : Γ ⊢[PRAAx] le w.X (two*w.S) := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 4 : PTm n) by ipra_pos)
    exact le_trans right (by ipra_le!)
  have hC : Γ ⊢[PRAAx] le (C c.T) (E c.T) := by ipra_le! with [hT] using [C,E]
  have hU := (vertical c.J c.T M (list c) hT hW).andE₂
  ipra_split!
  · exact hE
  · exact hES
  · exact hC
  · exact left
  · exact hX
  · exact hU
  · exact right_clearance _ _ _ _ _ (le_trans hE hES)
      (OrdinaryInvolutionBaseClear.clear c r.K r.κ zero hT h8 a.late)

theorem upper (hN : Γ ⊢[PRAAx] le (num 100) N)
    (poly : Γ ⊢[PRAAx] r.regular N y)
    (h : Γ ⊢[PRAAx] r.covers N y) (s : Γ ⊢[PRAAx] r.samples N y) :
    let a := r.plan N y
    Γ ⊢[PRAAx] analytic (a.model (r.polynomial N y)) a.B := by
  intro a
  let w := r.window N y
  ipra_rcases r.geometry N y hN as ⟨hE,hES,hC,left,hX,hU,_⟩
  exact estimates r.g w r.size r.x r.p r.B hE hES hC left hX hU (natural_inverse _) poly h s

theorem high_cut_of_analytic (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (h : Γ ⊢[PRAAx] analytic ((r.plan N y).model (r.polynomial N y)) (r.plan N y).B) :
    HighStageCut Γ N y one (reportSplitStage one (reportJT one y) (r.plan N y).L)
      (num 15) (gapDenominator (reportLT N)) := by
  let a := r.plan N y
  exact OrdinaryInvolutionUnitEndpoint.high_cut N y a.L a.k r.K r.κ (r.polynomial N y) a.B
    hN hy a.length_paid a.late (table_length r.g (r.window N y) r.size r.x r.p r.B) h

theorem high_cut (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (poly : Γ ⊢[PRAAx] r.regular N y)
    (h : Γ ⊢[PRAAx] r.covers N y) (s : Γ ⊢[PRAAx] r.samples N y) :
    HighStageCut Γ N y one (reportSplitStage one (reportJT one y) (r.plan N y).L)
      (num 15) (gapDenominator (reportLT N)) := by
  exact r.high_cut_of_analytic N y hN hy (r.upper N y hN poly h s)

end Rule

structure Inputs (y : PTm 1) where
  rule : Rule 1
  regular : unitContext ⊢[PRAAx] rule.regular cutoff y
  covers : unitContext ⊢[PRAAx] rule.covers cutoff y
  samples : unitContext ⊢[PRAAx] rule.samples cutoff y

theorem rh_of_analytic (a b : Rule 1)
    (ha : unitContext ⊢[PRAAx] analytic ((a.plan cutoff cutoff).model (a.polynomial cutoff cutoff))
      (a.plan cutoff cutoff).B)
    (hb : unitContext ⊢[PRAAx] analytic ((b.plan cutoff (two*cutoff)).model (b.polynomial cutoff (two*cutoff)))
      (b.plan cutoff (two*cutoff)).B) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  let p := a.plan cutoff cutoff
  let q := b.plan cutoff (two*cutoff)
  exact rh_of_high_stage_cut p.L q.L (length_paid cutoff cutoff p.L p.length_paid)
    (length_paid cutoff (two*cutoff) q.L q.length_paid)
    (a.high_cut_of_analytic _ _ hn hn ha)
    (b.high_cut_of_analytic _ _ hn (le_trans hn cutoff_le_double) hb)

theorem rh_of_mellin_estimates (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  exact rh_of_analytic a.rule b.rule (a.rule.upper _ _ hn a.regular a.covers a.samples)
    (b.rule.upper _ _ hn b.regular b.covers b.samples)

#print axioms Rule.geometry
#print axioms Rule.upper
#print axioms Rule.high_cut
#print axioms rh_of_mellin_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionMellinEndpoint
