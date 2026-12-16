import IPRADerivations.Algebra.DividedPowers.OrdinaryVelocity
import IPRADerivations.Algebra.DividedPowers.OrdinaryCubic
import IPRADerivations.Algebra.DividedPowers.OrdinaryConstants
import IPRADerivations.Algebra.DividedPowers.PointIteration
import IPRADerivations.Algebra.FiniteSeries.JetEulerMonomial
import IPRADerivations.Algebra.FiniteSeries.ScalarMap
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.JetRescaleAction
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # The velocity of the formal point and one more addition

Let `U(T)` be the cubic iteration and `T` the indeterminate, so that
`(U, T)` is the formal point of `y² + a x y = x + x³`. For the weighted
Euler derivation `w · T d/dT` with `w = 1 + 3 U² − a T`, the formal point
moves with velocity exactly `T`. No inverse of `w` is needed.

Adding the formal point to a point of velocity `m T` gives velocity
`(m + 1) T`, where `m` is the constant jet of `coeffScalar m`. Iterating
this along the point iteration gives multiplication by `m` the velocity
`m T`; at the modulus `p` it is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TableRing (atLength)
open Coefficients
open Euler (IsDerivationAt Velocity velocity_of_parameter)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- The constant jet of the natural number `m`. -/
def scalarJet (m : PTm n) : Jet c := constant c (coeffScalar c.q c.F c.R c.S m)

theorem scalar_jet_succ (m : PTm n) : scalarJet c (succ m) = scalarJet c m + 1 := by
  have pos := table_modulus_pos c
  have e : Γ ⊢[PRAAx] coeffScalar c.q c.F c.R c.S (succ m) ≐
      coeffAdd c.q c.F (coeffScalar c.q c.F c.R c.S m) (coeffUnit c.q c.F c.R c.S) :=
    (coeff_scale_succ c.q c.F m (coeffUnit c.q c.F c.R c.S) pos).eqTrans
      (sum_congr _ _ (.eqRefl _) (coeff_unit_one _ _ _ _ c.hq c.hF c.hR))
  unfold scalarJet
  rw [constant_congr c e]
  unfold constant
  rw [of_jet_congr c (jet_const_add _ _ _ _ _), of_jet_add]
  rfl

theorem scalar_jet_one : scalarJet c one = 1 :=
  (constant_congr c (coeff_unit_one c.q c.F c.R c.S c.hq c.hF c.hR)).trans rfl

/-- The formal point moves with velocity `T` for the weighted Euler derivation. -/
theorem formal_point_velocity (a : PTm n) :
    let b := atLength c (succ c.N)
    let U := ofJet b (cubicIteration c.q c.F c.R c.S c.N a c.N)
    let Y := ofJet b (indeterminateJet c.q c.F c.R c.S (succ c.N))
    Velocity (fun t => (1 + 3 * U ^ 2 - constant b a * Y) * eulerD b t) (constant b a) U Y Y := by
  intro b U Y
  have hY : eulerD b Y = Y :=
    of_jet_congr b (jet_euler_indeterminate c.q c.F c.R c.S (succ c.N) c.hq c.hF c.hR)
  have hc := ordinary_cubic c a
  simp only at hc
  exact velocity_of_parameter (euler_derivation b a) hY hc

/-- One more addition of a point of velocity `T` raises the speed by one. -/
theorem multiple_velocity_step (b : TableContext Γ) (a U Y X Z m : PTm n) (w : Jet b)
    (hn : Γ ⊢[PRAAx] le one b.N) (hU : Γ ⊢[PRAAx] entry U zero ≐ coeffZero b.q b.F)
    (hcU : ofJet b Y ^ 2 + constant b a * ofJet b U * ofJet b Y = ofJet b U + ofJet b U ^ 3)
    (hvU : Velocity (fun t => w * eulerD b t) (constant b a) (ofJet b U) (ofJet b Y) (ofJet b Y))
    (hc : ofJet b Z ^ 2 + constant b a * ofJet b X * ofJet b Z = ofJet b X + ofJet b X ^ 3)
    (hv : Velocity (fun t => w * eulerD b t) (constant b a) (ofJet b X) (ofJet b Z)
      (scalarJet b (succ m) * ofJet b Y)) :
    let X' := ofJet b (addX b.q b.F b.R b.S b.N a U Y X Z)
    let Z' := ofJet b (addY b.q b.F b.R b.S b.N a U Y X Z)
    Z' ^ 2 + constant b a * X' * Z' = X' + X' ^ 3 ∧
      Velocity (fun t => w * eulerD b t) (constant b a) X' Z' (scalarJet b (succ (succ m)) * ofJet b Y) := by
  intro X' Z'
  have hD := (euler_derivation b a).weighted w
  obtain ⟨hc', hv'⟩ := add_velocity b (fun t => w * eulerD b t) a U Y X Z hD hn hU hcU hc hvU hv
  refine ⟨hc', ?_⟩
  have e : ofJet b Y + scalarJet b (succ m) * ofJet b Y = scalarJet b (succ (succ m)) * ofJet b Y := by
    rw [scalar_jet_succ b (succ m)]
    ring
  rw [e] at hv'
  exact hv'

#print axioms scalar_jet_succ
#print axioms scalar_jet_one
#print axioms formal_point_velocity
#print axioms multiple_velocity_step

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
