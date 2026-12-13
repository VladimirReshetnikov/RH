import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryEventualTransfer

/-! Shift the lower dyadic exponent past a bound computed from the datum. The eventual estimates may have different thresholds on the two ordinary inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open RHContourTailGrid (x)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff unitContext)

def eventualNear (y : PTm 1) (k : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  [r.cofinalGuard r.tailOrder, le (scalarAt k (sndT (var 0))) cutoffCoordinate] ⊢[PRAAx]
    TerminalContext.nearRow r.movingInputs (movingOrder r.tailOrder)

theorem integers_of_eventual (y : PTm 1) (k : PTm 1) (near : eventualNear y k) :
    unitContext ⊢[PRAAx] integerRange y (Path.tailIndex cutoff y + scalarAt k x) := by
  let j := Path.tailIndex cutoff y
  exact eventual_transfer (ordinary y) (Path.chosen cutoff y (j + scalarAt k x)) cutoff y (j + scalarAt k x) k
    (le_add_left _ _) (le_add_right _ _) (shifted_dyadic j (scalarAt k x)) near

theorem rh_of_eventual_rows (first : ∃ k, eventualNear cutoff k)
    (second : ∃ k, eventualNear (two*cutoff) k) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  obtain ⟨j,a⟩ := first
  obtain ⟨k,b⟩ := second
  exact rh_of_integer_ranges _ _ (integers_of_eventual cutoff j a)
    (integers_of_eventual (two*cutoff) k b)

#print axioms integers_of_eventual
#print axioms rh_of_eventual_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
