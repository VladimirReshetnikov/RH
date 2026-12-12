import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTailIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected

/-! Fund the principal norm and the exceptional-prime supply before
choosing the observation clocks. Only the two moduli, twist, chart
length and order affect this enlargement of the starting index. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open OneSidedReportScaleTerms (reportLT)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (tailOrder)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHContourTailGrid (x)
open RHContourTailParameters (order)
open SignedGammaWindowSelection.Grid (scalarAt)

def OrdinaryInvolutionQueryRule.Request.supplyFloor (r : Request) (t : PTm 1) :=
  cutoffWithSupply supplyThreshold r.pairedSource (two*t)

namespace OrdinaryInvolutionBounded

variable {Γ : List (Fm PTm 1)}

namespace Path

private theorem same_supply (s g : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)
    (hq : s.leftModulus = g.leftModulus) (hm : s.rightModulus = g.rightModulus)
    (hd : s.twist = g.twist) (hJ : s.length = g.length) :
    cutoffWithSupply supplyThreshold s t = cutoffWithSupply supplyThreshold g t := by
  cases s
  cases g
  simp only at hq hm hd hJ
  subst_vars
  rfl

private theorem unchanged (b r : Request) (hN : r.N = b.N) (hy : r.y = b.y) :
    r.supplyFloor r.tailOrder = b.supplyFloor b.tailOrder := by
  have width : r.plan.chart.T = b.plan.chart.T := by
    change num 16*reportLT r.N = num 16*reportLT b.N
    rw [hN]
  have exponents : tailOrder r = tailOrder b := congrArg (fun T => succ (order T)) width
  have fields := b.sameFrame r hN hy
  exact (congrArg r.supplyFloor exponents).trans
    (same_supply r.pairedSource b.pairedSource (two*b.tailOrder) rfl rfl fields.2.2.2 fields.1)

def supplyIndex (N y : PTm 1) :=
  let b := (basis N y zero).base
  tailIndex N y + binaryLength (b.supplyFloor b.tailOrder)

end Path

theorem Parameters.supply_floor (s : Parameters) (N y : PTm 1) :
    let r := s.actual N y
    let L := r.initialLength s.W s.D s.c (s.level N y)
    let j := Path.supplyIndex N y
    Γ ⊢[PRAAx] le (r.supplyFloor r.tailOrder) (unit j) ⋏
      le (pw two (two*(two*succ (scalarAt (r.observation L).nearOrder x)))) (unit j) := by
  intro r L j
  let b := (basis N y zero).base
  have width : Γ ⊢[PRAAx] le (unit (Path.tailIndex N y)) (unit j) :=
    unit_monotone (le_add_right _ _)
  refine .andI ?_ (le_trans (s.tail_floor N y).andE₂ width)
  rw [Path.unchanged b r rfl rfl]
  exact le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _))

#print axioms Parameters.supply_floor

end OrdinaryInvolutionBounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
