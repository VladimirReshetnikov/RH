import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAverageOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUniformSource

/-! # A two-query criterion with the unipotent average as range

At each request the source shape must fit the width of a column
isometry with this range. Its moment, translations and trace tests
follow from the two matrix equations. The selected determinant
still needs the uniform estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request)

def averageOrbit :=
  let S := r.movingInputs
  (u.averageProjection r).uniformAssembly S (movingOrder r.tailOrder) (fieldDiscriminant S)

def averageConditions :=
  let S := r.movingInputs
  u.sourceShape r ⋏ le one u.data.frame.power ⋏ u.averageInput r ⋏
    (u.averageProjection r).uniformTests S (movingOrder r.tailOrder) (fieldDiscriminant S)

theorem check_average (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (ref : u.reference = true)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.averageConditions r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (u.averageOrbit r) := by
  dsimp only [averageConditions] at h
  ipra_rcases h as ⟨shape,power,inp,tests⟩
  have fields := query_fields r u.data hN
  exact check_uniform_orbit r (u.averageProjection r) hN fields.andE₁.andE₁ fields.andE₂.andE₁
    (u.orbit_of_average r hN shape power ref inp) tests

def averageAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  u.reference = true ∧ ([R.supplyGuard R.tailOrder] ⊢[PRAAx] u.averageConditions R)

theorem at_average (y : PTm 1) (h : u.averageAt y) :
    let R := (supplied y).actual cutoff y
    suppliedOrbit y (u.averageOrbit R) :=
  u.check_average _ (le_add_left _ _) h.1 h.2

#print axioms check_average
#print axioms at_average

end GaussianWitness

theorem rh_of_average (u v : GaussianWitness)
    (h : u.averageAt cutoff) (k : v.averageAt (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_average cutoff h) (v.at_average (two*cutoff) k)

#print axioms rh_of_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
