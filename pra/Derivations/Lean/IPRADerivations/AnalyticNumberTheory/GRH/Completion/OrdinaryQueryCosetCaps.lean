import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCutCaps

/-! # Ordinary RH from the remaining estimates on two computed projections

The supplied queries determine the prefix, basis, multiplicity and
clearing. Each request still needs the determinant and geometric
estimates expressed by uniformCaps on its resulting projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request) (K : PTm 1)

def cosetProjection := (u.cosetSource r).averageProjection r

theorem coset_orbit_data (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.cosetProjection r).orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs) := by
  have src := u.coset_source r hN
  exact (u.cosetSource r).orbit_of_cut r cosetTest (u.selectedData r) hN
    src.andE₁ src.andE₂.andE₁ rfl src.andE₂.andE₂

def cosetCapsAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  let S := R.movingInputs
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] (u.cosetProjection R).uniformCaps S
    (movingOrder R.tailOrder) (fieldDiscriminant S) K

theorem at_coset_caps (y : PTm 1) (h : u.cosetCapsAt K y) :
    let R := (supplied y).actual cutoff y
    suppliedOrbit y (quotedOrbit R (u.cosetProjection R) K) := by
  intro R
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) R.N := le_add_left _ _
  have fields := query_fields R (u.cosetSource R).data hN
  exact check_quoted_orbit R (u.cosetProjection R) K hN fields.andE₁.andE₁ fields.andE₂.andE₁
    (u.coset_orbit_data R hN) h

#print axioms coset_orbit_data
#print axioms at_coset_caps

end GaussianWitness

theorem rh_of_coset_caps (u v : GaussianWitness) (K L : PTm 1)
    (h : u.cosetCapsAt K cutoff) (k : v.cosetCapsAt L (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_coset_caps K cutoff h) (v.at_coset_caps L (two*cutoff) k)

#print axioms rh_of_coset_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
