import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialBudget

/-! Specialize the first-disk comparison to the ordinary real
continuation. Its long grid has the compact contour mesh, with
the cutoff extended to include the entire initial real window. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleClock (degreeProgram)
open DecayGridConcrete (scalarAt_var)
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderCenterName (source)
open RHContourChartPoles (pole)
open RHContourInitialApproximation (signed opening)
open RHContourInitialBudget (cost)
open RHContourInitialDisk (on_disk)
open RHContourInitialDiskFit (approximation)
open RHContourInitialTails (denominator)
open RHContourMellinModel (regular)
open RHContourRealCentre (point direction)
open WeightedContourRH (chartOrigin)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t F m : PTm 1)

def initialDegree := inst3 degreeProgram zero (r.initialDigits W D c P) (var 0)
def initialLength := r.l+succ (r.initialLevel W D c P)

def realRegular := regular modulus r.w.J (r.realStage t m) (unit (r.realStage t m))
def realTwisted := twistedRoots modulus r.d r.w.J (r.realStage t m)

theorem initialApproximation (U H T : PTm 1)
    (tests : Γ ⊢[PRAAx] r.initialTests W D c P t F m U H)
    (model : Γ ⊢[PRAAx] opening modulus r.d r.w.J (r.realStage t m) (unit (r.realStage t m))
      m W r.w.E D r.κ F T)
    (paid : Γ ⊢[PRAAx] le (cost modulus r.d r.w.J U H T F*unit (r.initialDigits W D c P+two)) (unit m)) :
    let g := r.realGrid W D c P
    let h := r.longGrid (r.initialLength W D c P)
    let poly := signed g h r.payload (var 0) (r.initialLevel W D c P) m r.K r.κ (r.initialDegree W D c P)
    Γ ⊢[PRAAx] approximation poly r.K (pole r.w.J r.w.C r.w.E) r.w.f (chartOrigin r.w.J)
      (r.realRegular t m) (r.realTwisted t m) (point r.w.J W r.w.E D zero) (direction W r.w.E D)
      (r.initialDigits W D c P+two) := by
  intro g h poly
  let k := r.initialLevel W D c P
  let L := r.initialLength W D c P
  let u := r.realStage t m
  let A := r.realCost t F m
  let R := denominator k L m A
  have src : Γ ⊢[PRAAx] source modulus r.d := tests.andE₁
  unfold source at src
  ipra_rcases src as ⟨hq,hd,odd,cop⟩
  have read := on_disk (Γ := Γ) g modulus r.d r.b (succ r.m) r.clock L r.payload
    (r.initialClock k L m A) W r.w.E D R (var 0) modulus r.d r.w.J k L m u (unit u)
    r.p r.w.C r.K r.κ U H F T (r.initialDegree W D c P) (r.initialDigits W D c P+two)
  simp only [scalarAt_var] at read
  exact read hq hd odd cop tests.andE₂.andE₂ model paid

#print axioms initialApproximation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
