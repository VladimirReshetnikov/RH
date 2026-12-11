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
def covers := OrdinaryInvolutionMellinTable.covers r.g (r.window N y) r.size r.x r.p r.B
def samples := OrdinaryInvolutionMellinTable.samples r.g (r.window N y) r.size r.x r.p r.B

theorem upper (hN : Γ ⊢[PRAAx] le (num 100) N)
    (h : Γ ⊢[PRAAx] r.covers N y) (s : Γ ⊢[PRAAx] r.samples N y) :
    let a := r.plan N y
    Γ ⊢[PRAAx] analytic (a.model (r.polynomial N y)) a.B := by
  intro a
  let c := a.chart
  let w := r.window N y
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
  exact estimates r.g w r.size r.x r.p r.B hE hES hC left hX hU (natural_inverse _) h s

theorem high_cut (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (h : Γ ⊢[PRAAx] r.covers N y) (s : Γ ⊢[PRAAx] r.samples N y) :
    HighStageCut Γ N y one (reportSplitStage one (reportJT one y) (r.plan N y).L)
      (num 15) (gapDenominator (reportLT N)) := by
  let a := r.plan N y
  exact OrdinaryInvolutionUnitEndpoint.high_cut N y a.L a.k r.K r.κ (r.polynomial N y) a.B
    hN hy a.length_paid a.late (table_length r.g (r.window N y) r.size r.x r.p r.B)
    (r.upper N y hN h s)

end Rule

structure Inputs (y : PTm 1) where
  rule : Rule 1
  covers : unitContext ⊢[PRAAx] rule.covers cutoff y
  samples : unitContext ⊢[PRAAx] rule.samples cutoff y

theorem rh_of_mellin_estimates (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  let p := a.rule.plan cutoff cutoff
  let q := b.rule.plan cutoff (two*cutoff)
  exact rh_of_high_stage_cut p.L q.L (length_paid cutoff cutoff p.L p.length_paid)
    (length_paid cutoff (two*cutoff) q.L q.length_paid)
    (a.rule.high_cut _ _ hn hn a.covers a.samples)
    (b.rule.high_cut _ _ hn (le_trans hn cutoff_le_double) b.covers b.samples)

#print axioms Rule.upper
#print axioms Rule.high_cut
#print axioms rh_of_mellin_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionMellinEndpoint
