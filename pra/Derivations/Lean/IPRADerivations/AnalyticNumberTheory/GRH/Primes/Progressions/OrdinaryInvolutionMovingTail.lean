import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMovingSource
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTailIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowIntegerSmoothing

/-! The scalar estimate at the doubled near order uses the arithmetic
fields of the actual ordinary tail window. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open RHContourTailParameters (order)
open SignedGammaWindowSelection.Grid (scalarAt)

theorem moving_fields (r : Request) (L : PTm 1) :
    let g := r.observation L
    r.movingInputs.twist = (atCutoff g.source).twist ∧
      r.movingInputs.leftModulus = (atCutoff g.source).modulus ∧
      r.movingInputs.length = scalarAt (RHContourQuery.lift r.w.J) (sndT (var 0)) ∧
      movingOrder r.tailOrder = scalarAt (two*succ g.nearOrder) (sndT (var 0)) := by
  intro g
  exact ⟨rfl,rfl,rfl,movingOrder_eq (order r.plan.chart.T)⟩

#print axioms moving_fields

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
