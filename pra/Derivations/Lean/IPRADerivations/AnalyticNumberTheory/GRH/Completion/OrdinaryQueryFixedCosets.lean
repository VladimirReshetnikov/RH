import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLinearCosets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFixedEstimates

/-! A fixed rational matrix criterion for the two ordinary queries.
The same table at mesh zero supplies the rank and norm estimates.
The product comparison uses the corresponding coefficient list. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalRateAccount (Radii)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request) (b : Radii)

def fixedTests :=
  let S := r.movingInputs
  (u.linearSource r).fixedEstimates S (movingOrder r.tailOrder) (fieldDiscriminant S) b

def fixedAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] u.fixedTests R b

def fixedBound :=
  let S := r.movingInputs
  (u.linearSource r).linearBound S (movingOrder r.tailOrder) (fieldDiscriminant S)

theorem fixed_rank_bounds (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let w := u.linearSource r
    let S := r.movingInputs
    let k := w.orbit.selectedRank S (movingOrder r.tailOrder) (fieldDiscriminant S)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one k ⋏ le k w.orbit.frame.trace.columns := by
  intro w S k
  apply query_rank_bounds r w hN
  exact ((u.cosetProjection r).decoded_orbit S (movingOrder r.tailOrder)
    (fieldDiscriminant S)).symm ▸ u.coset_orbit_data r hN

theorem at_fixed_orbit (y : PTm 1) (h : u.fixedAt b y) :
    let R := (supplied y).actual cutoff y
    suppliedOrbit y (u.linearOrbit R b (u.fixedBound R)) := by
  intro R
  have hr := u.fixed_rank_bounds R (le_add_left _ _)
  exact u.at_linear_orbit b (u.fixedBound R) y
    ((u.linearSource R).linear_of_fixed R.movingInputs (movingOrder R.tailOrder)
      (fieldDiscriminant R.movingInputs) b hr.andE₂ h)

#print axioms fixed_rank_bounds
#print axioms at_fixed_orbit

end GaussianWitness

theorem rh_of_fixed_cosets (u v : GaussianWitness) (a b : Radii)
    (h : u.fixedAt a cutoff) (k : v.fixedAt b (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_fixed_orbit a cutoff h) (v.at_fixed_orbit b (two*cutoff) k)

#print axioms rh_of_fixed_cosets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
