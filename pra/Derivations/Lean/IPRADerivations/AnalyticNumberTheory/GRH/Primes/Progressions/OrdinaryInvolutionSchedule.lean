import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionShiftEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourStage

/-! Choose the common retained split and principal report length
from the fixed chart, model constants and local cap. The polynomial
and all root lists are computed only after that choice. -/

set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 2700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionContourEndpoint (lengthFloor)
open OrdinaryInvolutionFixedScale (window)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionTowerContour (Chart)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open RHContourListLengths (clock slope)
open RHContourShiftContinuation (seedPrecision)
open RHContourStage (stage both_lists)
open RHContourTubeContinuation (T)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Plan (n : ℕ) where
  N : PTm n
  y : PTm n
  K : PTm n
  κ : PTm n
  B : PTm n
  R : PTm n

open RHContourWindow (Window)

theorem precision_eq (w : Window n) (B : PTm n) :
    seedPrecision w B =
      RHContourShiftOrder.digits w.Ru w.Rt w.S w.Bc (RHContourContinuation.L w) B
        (RHContourShiftContinuation.degree w B + (one+one)) (T w) w.D := rfl

namespace Plan

variable (p : Plan n)

def J := reportJT one p.y
def width := num 16*reportLT p.N
def frame : Chart n := ⟨p.J,p.width,zero,zero⟩
def reserve := lengthFloor p.N p.y+p.frame.r.split+p.R
def k :=
  let w := window p.frame p.K p.κ zero
  stage (slope modulus p.frame.d p.J) w.S w.Bc (RHContourContinuation.L w) p.B (T w) w.D p.reserve
def L := unit p.k
def chart : Chart n := ⟨p.J,p.width,p.L,p.k⟩
def model (Pw : PTm n) := window p.chart p.K p.κ Pw
def digits := seedPrecision (p.model zero) p.B

theorem paid : Γ ⊢[PRAAx] le (succ p.reserve*succ p.digits) p.k := by
  let w := window p.frame p.K p.κ zero
  have h := both_lists (Γ := Γ) modulus p.frame.d p.J w.S w.Bc (RHContourContinuation.L w) p.B
    (T w) w.D p.reserve (by ipra_le! using [modulus])
  simpa only [digits,precision_eq,RHContourShiftContinuation.degree,model,w,window,
    OrdinaryInvolutionCompactEndpoint.window,OrdinaryInvolutionTubeEndpoint.model,
    RHContourTubeContradiction.window,Window.Bc,Window.D,Window.Mw,Window.R,Window.rb,
    Window.r0,RHContourContinuation.L,T,OrdinaryInvolutionCompactEndpoint.total,
    OrdinaryInvolutionCompactEndpoint.reserve,OrdinaryInvolutionSingleCover.budget,
    Chart.Ru,Chart.Rt,Chart.d,Chart.r,chart,frame,L,k] using h

theorem large : Γ ⊢[PRAAx] le p.reserve p.k :=
  le_trans (le_succ_self _) (le_trans (ContourJoinTwoLists.refinement_ge _ _ (Common.one_le_succ _))
    (paid p))

theorem late : Γ ⊢[PRAAx] le p.chart.r.split p.k :=
  le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (large p)

theorem length_paid : Γ ⊢[PRAAx] le (lengthFloor p.N p.y) p.L :=
  le_trans (le_trans (le_add_right _ _) (le_add_right _ _))
    (le_trans (large p) (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _)))

/-- The free multiplier can absorb further analytic error budgets. -/
theorem both_clocks :
    Γ ⊢[PRAAx] le (succ p.R*succ p.digits) p.k ⋏ le p.k (prescribedStage modulus p.J p.L) := by
  have small : Γ ⊢[PRAAx] le p.R p.reserve := le_add_left _ _
  exact .andI (le_trans (mul_le_mul_right _ (Common.succ_le_succ small)) (paid p))
    (clock modulus p.J p.k (by ipra_le! using [modulus]) (unit_positive _)).andE₁

end Plan

#print axioms Plan.paid
#print axioms Plan.late
#print axioms Plan.length_paid
#print axioms Plan.both_clocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionSchedule
