import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFixedCosets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexComputedRadii

/-! # Two fixed rational tables with computed bounds

Each request needs a rank test and one product comparison. The table
itself fixes the two radii entering that comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 43000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request)

def queryRadii :=
  let S := r.movingInputs
  (u.linearSource r).computedRadii S (movingOrder r.tailOrder) (fieldDiscriminant S)

def computedTests :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let w := u.linearSource r
  w.linearRank S t D ⋏ w.fixedProduct S t D (u.queryRadii r)

def computedAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] u.computedTests R

theorem fixed_at_computed (y : PTm 1) (h : u.computedAt y) :
    let R := (supplied y).actual cutoff y
    u.fixedAt (u.queryRadii R) y := by
  intro R
  let S := R.movingInputs
  exact (u.linearSource R).fixed_of_computed S (movingOrder R.tailOrder)
    (fieldDiscriminant S) h.andE₁ h.andE₂

#print axioms fixed_at_computed

end GaussianWitness

theorem rh_of_computed_cosets (u v : GaussianWitness)
    (h : u.computedAt cutoff) (k : v.computedAt (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_fixed_cosets u v _ _ (u.fixed_at_computed cutoff h) (v.fixed_at_computed _ k)

#print axioms rh_of_computed_cosets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
