import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionActualOpening
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCenterRow

/-! The fixed upward-rounded centre and its factorial denominator
are valid for the full range of cutoffs on the initial real window. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Parameters

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourAnchorPayment (padding)
open RHContourTailCentre (height)

variable {Γ : List (Fm PTm 1)} (s : Parameters) (N y : PTm 1)

private theorem three (a b : PTm 1) : Γ ⊢[PRAAx] le (num 3) (a+succ (two+b)) := by ipra_le!

theorem center_slack (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let r := s.actual N y
    let L := r.initialLength s.W s.D s.c (s.level N y)
    Γ ⊢[PRAAx] RHContourCenterRow.ready modulus r.d r.w.J (s.stage N y)
      (s.precision N y) r.κ L (fact (height (r.longGrid L))) := by
  intro r L
  let a := basis N y s.A
  let P := s.level N y
  let t := s.stage N y
  have frame := a.base.sameFrame r rfl rfl
  have digits : s.precision N y = a.base.precision s.W s.D s.c P s.F a.U a.V one :=
    (a.base.sameSchedule s.W s.D s.c P t s.F a.U a.V one r rfl rfl).2.2
  refine .andI (r.selected hN) (.andI ?_ (.andI ?_ ?_))
  · rw [frame.2.2.2,frame.1]
    exact le_add_right _ _
  · rw [frame.2.2.2,frame.1,digits]
    exact .eqRefl _
  · have clock : Γ ⊢[PRAAx] le (L+num 4) (RHContourTailParameters.precision L) := by
      ipra_le! using [RHContourTailParameters.precision]
    exact le_trans (unit_monotone clock) (le_trans (r.long_room L (three _ _)) (le_fact _))

#print axioms center_slack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Parameters
