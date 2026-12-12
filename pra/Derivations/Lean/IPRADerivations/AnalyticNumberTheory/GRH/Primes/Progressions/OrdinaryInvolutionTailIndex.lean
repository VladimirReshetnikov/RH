import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPairedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionActualOpening

/-! Choose the first integer cutoff from the prior request. The cofinal
floor depends only on the two moduli, twist, chart length and exponent.
Later choices of mesh, horizon and observation precision leave it fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 3800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra

def OrdinaryInvolutionQueryRule.Request.tailOrder (r : OrdinaryInvolutionQueryRule.Request) :=
  succ (RHContourTailParameters.order r.plan.chart.T)

namespace OrdinaryInvolutionBounded

open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open OneSidedReportScaleTerms (reportLT)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (tailOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RHContourTailGrid (at_base x)
open RHContourTailParameters (order)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

namespace Path

private theorem same_floor (s g : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)
    (hq : s.leftModulus = g.leftModulus) (hm : s.rightModulus = g.rightModulus)
    (hd : s.twist = g.twist) (hJ : s.length = g.length) :
    cutoffWithPlaces s t = cutoffWithPlaces g t := by
  cases s
  cases g
  simp only at hq hm hd hJ
  subst_vars
  rfl

private def index (r : Request) :=
  binaryLength (r.cofinalFloor (tailOrder r))+two*(two*tailOrder r)

def tailIndex (N y : PTm 1) := index (basis N y zero).base

private theorem same_index (b r : Request) (hN : r.N = b.N) (hy : r.y = b.y) :
    index r = index b := by
  have width : r.plan.chart.T = b.plan.chart.T := by
    change num 16*reportLT r.N = num 16*reportLT b.N
    rw [hN]
  have exponents : tailOrder r = tailOrder b := congrArg (fun T => succ (order T)) width
  have fields := b.sameFrame r hN hy
  have floor : r.cofinalFloor (tailOrder b) = b.cofinalFloor (tailOrder b) :=
    same_floor r.pairedSource b.pairedSource (two*tailOrder b) rfl rfl fields.2.2.2 fields.1
  exact (congrArg (fun t => binaryLength (r.cofinalFloor t)+two*(two*t)) exponents).trans
    (congrArg (fun c => binaryLength c+two*(two*tailOrder b)) floor)

private theorem paid_tail (b r : Request) (L : PTm 1) (hN : r.N = b.N) (hy : r.y = b.y) :
    Γ ⊢[PRAAx] le (r.cofinalFloor (tailOrder r)) (unit (index b)) ⋏
      le (pw two (two*(two*succ (scalarAt (r.observation L).nearOrder x)))) (unit (index b)) := by
  have read : Γ ⊢[PRAAx] scalarAt (r.observation L).nearOrder x ≐ order r.plan.chart.T :=
    at_base _
  rw [← same_index b r hN hy]
  ipra_rw [read]
  exact .andI (le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_right _ _)))
    (unit_monotone (le_add_left _ _))

end Path

theorem Parameters.tail_floor (s : Parameters) (N y : PTm 1) :
    let r := s.actual N y
    let L := r.initialLength s.W s.D s.c (s.level N y)
    let j := Path.tailIndex N y
    Γ ⊢[PRAAx] le (r.cofinalFloor (tailOrder r)) (unit j) ⋏
      le (pw two (two*(two*succ (scalarAt (r.observation L).nearOrder x)))) (unit j) := by
  intro r L j
  exact Path.paid_tail (basis N y zero).base r L rfl rfl

#print axioms Parameters.tail_floor

end OrdinaryInvolutionBounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
