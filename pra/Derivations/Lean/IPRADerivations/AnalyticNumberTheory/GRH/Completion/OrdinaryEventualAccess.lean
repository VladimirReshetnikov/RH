import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMovingTail

/-! Expose the four fields used to compare moving inputs without reducing the underlying chart and observation programs. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OneSidedReportScaleTerms (reportLT)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionLogEulerRows (modulus)
open NearRowsBlockGrid (lift)

theorem moving_twist (r : Request) :
    r.movingInputs.twist = lift (RHContourQuery.lift r.d) := rfl

theorem moving_modulus (r : Request) :
    r.movingInputs.leftModulus = lift (RHContourQuery.lift modulus) := rfl

theorem moving_length (r : Request) :
    r.movingInputs.length = lift (RHContourQuery.lift r.w.J) := rfl

theorem chart_width (r : Request) :
    r.plan.chart.T = num 16 * reportLT r.N := rfl

#print axioms moving_twist
#print axioms moving_modulus
#print axioms moving_length
#print axioms chart_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
