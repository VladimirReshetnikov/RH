import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryEventualAccess

/-! Change the fixed observation schedule while keeping the original moving inputs. The interval transfer uses only the twist, left modulus, chart length and near order. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OneSidedReportScaleTerms (reportLT)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open RHContourTailParameters (order)
open SignedGammaWindowSelection.Grid (scalarAt)

theorem moving_fields_of_same_frame (b r : Request) (L : PTm 1)
    (hN : r.N = b.N) (hy : r.y = b.y) :
    let g := r.observation L
    b.movingInputs.twist = (atCutoff g.source).twist ∧
      b.movingInputs.leftModulus = (atCutoff g.source).modulus ∧
      b.movingInputs.length = scalarAt (RHContourQuery.lift r.w.J) (sndT (var 0)) ∧
      movingOrder b.tailOrder = scalarAt (two*succ g.nearOrder) (sndT (var 0)) := by
  intro g
  have frame := b.sameFrame r hN hy
  have w : r.plan.chart.T = b.plan.chart.T := by rw [chart_width,chart_width,hN]
  have o : r.tailOrder = b.tailOrder := congrArg (fun T => succ (order T)) w
  have twist : b.movingInputs.twist = r.movingInputs.twist := by
    rw [moving_twist,moving_twist,frame.2.2.2]
  have modulus : b.movingInputs.leftModulus = r.movingInputs.leftModulus :=
    (moving_modulus b).trans (moving_modulus r).symm
  have length : b.movingInputs.length = r.movingInputs.length := by
    rw [moving_length,moving_length,frame.1]
  have h := r.moving_fields L
  exact ⟨twist.trans h.1,modulus.trans h.2.1,length.trans h.2.2.1,
    (congrArg movingOrder o.symm).trans h.2.2.2⟩

#print axioms moving_fields_of_same_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
