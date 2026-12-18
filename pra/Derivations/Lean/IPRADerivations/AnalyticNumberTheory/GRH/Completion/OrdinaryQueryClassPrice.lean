import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMeasuredCosets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexClassRate

/-! Two signed comparisons on the original input pools suffice.
The costs use the computed column maximum before greedy selection. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness)

def peakTest (r : Request) (j : PTm 1) :=
  let S := r.movingInputs
  (u.cosetProjection r).peakPrice S (movingOrder r.tailOrder) (fieldDiscriminant S) j

theorem measured_of_peak (r : Request) (j : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (pay : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.peakTest r j) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.measuredTest r := by
  have disc := field_of_supply r r.tailOrder hN
  exact (u.cosetProjection r).measured_of_peak_price _ _ _ (query_modulus r)
    (r.supply_sources r.tailOrder) Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁
    (.andI disc.andE₁ disc.andE₂.andE₁) (u.coset_orbit_data r hN) j pay

def peakAt (y j : PTm 1) : Prop :=
  let r := (supplied y).actual cutoff y
  [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.peakTest r j

theorem measured_at_of_peak {y j : PTm 1} (h : u.peakAt y j) : u.measuredAt y :=
  u.measured_of_peak _ j (le_add_left _ _) h

#print axioms measured_of_peak

end GaussianWitness

theorem rh_of_peak_prices (u v : GaussianWitness) {i j : PTm 1}
    (h : u.peakAt cutoff i) (k : v.peakAt (two*cutoff) j) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_measured_cosets u v (u.measured_at_of_peak h) (v.measured_at_of_peak k)

#print axioms rh_of_peak_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
