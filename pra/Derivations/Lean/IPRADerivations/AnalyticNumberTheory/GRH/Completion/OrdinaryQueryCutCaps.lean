import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCutKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryQuotedOrbit

/-! # Ordinary RH from two restricted reference projections

Each query can choose its own numerical selection test and data.
The tests act on group coordinates before forming the compression.
Local clearing still leaves the normalized columns unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request) (w : PTm 2) (t K : PTm 1)

theorem conditions_of_cut (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (ref : u.reference = true)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] selectedAverageTests r u.data w t (u.generated r).W u.s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.compressionConditions r (u.generated r).W := by
  dsimp only [compressionConditions]
  rw [ref]
  let W := (u.generated r).W
  have tests := compressionTests_of_cut r u.data w t W u.s u.clock hN h
  have sums := compressionSums_of_traces r u.data true u.clock W u.s hN tests.andE₂.andE₂
  dsimp only [compressionTests] at tests
  exact .andI tests.andE₁ (.andI tests.andE₂.andE₁
    (.andI sums (moment_of_cut r u.data w t W u.s hN h)))

theorem orbit_of_cut (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (shape : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.sourceShape r)
    (power : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one u.data.frame.power)
    (ref : u.reference = true)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] selectedAverageTests r u.data w t (u.generated r).W u.s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.averageProjection r).orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs) :=
  (u.cleared r).orbit_of_compression r hN (u.raw_of_shape r shape power)
    (u.cleared_compression r (u.conditions_of_cut r w t hN ref h))

def cutCaps :=
  let S := r.movingInputs
  u.sourceShape r ⋏ le one u.data.frame.power ⋏ selectedAverageTests r u.data w t (u.generated r).W u.s ⋏
    (u.averageProjection r).uniformCaps S (movingOrder r.tailOrder) (fieldDiscriminant S) K

theorem check_cut_caps (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (ref : u.reference = true)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.cutCaps r w t K) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (quotedOrbit r (u.averageProjection r) K) := by
  dsimp only [cutCaps] at h
  ipra_rcases h as ⟨shape,power,inp,tests⟩
  have fields := query_fields r u.data hN
  exact check_quoted_orbit r (u.averageProjection r) K hN fields.andE₁.andE₁ fields.andE₂.andE₁
    (u.orbit_of_cut r w t hN shape power ref inp) tests

def cutCapsAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  u.reference = true ∧ ([R.supplyGuard R.tailOrder] ⊢[PRAAx] u.cutCaps R w t K)

theorem at_cut_caps (y : PTm 1) (h : u.cutCapsAt w t K y) :
    let R := (supplied y).actual cutoff y
    suppliedOrbit y (quotedOrbit R (u.averageProjection R) K) :=
  u.check_cut_caps _ w t K (le_add_left _ _) h.1 h.2

#print axioms conditions_of_cut
#print axioms orbit_of_cut
#print axioms check_cut_caps
#print axioms at_cut_caps

end GaussianWitness

theorem rh_of_cut_caps (u v : GaussianWitness) (w w' : PTm 2) (t t' K L : PTm 1)
    (h : u.cutCapsAt w t K cutoff) (k : v.cutCapsAt w' t' L (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_cut_caps w t K cutoff h) (v.at_cut_caps w' t' L (two*cutoff) k)

#print axioms rh_of_cut_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
