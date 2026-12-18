import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAverageOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryQuotedOrbit

/-! # Two average projections with computed determinant prices

Each query may use its own source shape and logarithm precision.
The geometric comparison uses the signed archimedean amounts.
There are no additional scalar fees at the finite places. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request) (K : PTm 1)

def averageCaps :=
  let S := r.movingInputs
  u.sourceShape r ⋏ le one u.data.frame.power ⋏ u.averageInput r ⋏
    (u.averageProjection r).uniformCaps S (movingOrder r.tailOrder) (fieldDiscriminant S) K

theorem check_average_caps (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (ref : u.reference = true)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.averageCaps r K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (quotedOrbit r (u.averageProjection r) K) := by
  dsimp only [averageCaps] at h
  ipra_rcases h as ⟨shape,power,inp,tests⟩
  have fields := query_fields r u.data hN
  exact check_quoted_orbit r (u.averageProjection r) K hN fields.andE₁.andE₁ fields.andE₂.andE₁
    (u.orbit_of_average r hN shape power ref inp) tests

def averageCapsAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  u.reference = true ∧ ([R.supplyGuard R.tailOrder] ⊢[PRAAx] u.averageCaps R K)

theorem at_average_caps (y : PTm 1) (h : u.averageCapsAt K y) :
    let R := (supplied y).actual cutoff y
    suppliedOrbit y (quotedOrbit R (u.averageProjection R) K) :=
  u.check_average_caps _ K (le_add_left _ _) h.1 h.2

#print axioms check_average_caps
#print axioms at_average_caps

end GaussianWitness

theorem rh_of_average_caps (u v : GaussianWitness) (K L : PTm 1)
    (h : u.averageCapsAt K cutoff) (k : v.averageCapsAt L (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_average_caps K cutoff h) (v.at_average_caps L (two*cutoff) k)

#print axioms rh_of_average_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
