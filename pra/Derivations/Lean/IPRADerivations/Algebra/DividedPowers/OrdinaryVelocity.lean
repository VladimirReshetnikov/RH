import IPRADerivations.Algebra.DividedPowers.EulerVelocityAddition
import IPRADerivations.Algebra.DividedPowers.OrdinaryEuler
import IPRADerivations.Algebra.DividedPowers.OrdinaryAddition
import IPRADerivations.Algebra.DividedPowers.OrdinaryInverse

/-! # Velocities of points of ordinary jets under the Euler derivation

`eulerD` (T d/dT) is a derivation of the ordinary jet ring that kills
constants. The ordinary addition program `addX`, `addY` clears its
denominator `1 − x z` with one computed inverse. So the sum of two points
of the translated cubic is again on the cubic, and its velocity is the
sum of the two velocities. The modulus of the context is arbitrary: in
characteristic `p` the statement is the same. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients
open Euler (IsDerivationAt Velocity den numX numY velocity_add curve_add)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- The Euler derivation kills the constant jet of the curve parameter. -/
theorem euler_derivation (a : PTm n) :
    IsDerivationAt (eulerD c) (ofJet c (jetConst c.q c.F c.N a)) :=
  ⟨eulerD_add c, eulerD_mul c, eulerD_const c a⟩

/-- The ordinary sum of two points of the cubic is on the cubic and moves with the
sum of their velocities, for any derivation `D` that kills the parameter (for example
`eulerD`, or `eulerD` times a fixed jet). The first coordinate of the first point must
start at zero, so that `1 − x z` is a unit. -/
theorem add_velocity (D : Jet c → Jet c) (a x y z w : PTm n)
    (hD : IsDerivationAt D (ofJet c (jetConst c.q c.F c.N a))) (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F) {r s : Jet c}
    (h : ofJet c y ^ 2 + ofJet c (jetConst c.q c.F c.N a) * ofJet c x * ofJet c y =
      ofJet c x + ofJet c x ^ 3)
    (k : ofJet c w ^ 2 + ofJet c (jetConst c.q c.F c.N a) * ofJet c z * ofJet c w =
      ofJet c z + ofJet c z ^ 3)
    (u : Velocity D (ofJet c (jetConst c.q c.F c.N a)) (ofJet c x) (ofJet c y) r)
    (v : Velocity D (ofJet c (jetConst c.q c.F c.N a)) (ofJet c z) (ofJet c w) s) :
    ofJet c (addY c.q c.F c.R c.S c.N a x y z w) ^ 2 +
        ofJet c (jetConst c.q c.F c.N a) * ofJet c (addX c.q c.F c.R c.S c.N a x y z w) *
          ofJet c (addY c.q c.F c.R c.S c.N a x y z w) =
      ofJet c (addX c.q c.F c.R c.S c.N a x y z w) +
        ofJet c (addX c.q c.F c.R c.S c.N a x y z w) ^ 3 ∧
    Velocity D (ofJet c (jetConst c.q c.F c.N a))
      (ofJet c (addX c.q c.F c.R c.S c.N a x y z w))
      (ofJet c (addY c.q c.F c.R c.S c.N a x y z w)) (r + s) := by
  have inv : ofJet c (inverseProduct c.q c.F c.R c.S c.N x z) * den (ofJet c x) (ofJet c z) = 1 :=
    inverse_product c x z hn hx
  have unit : IsUnit (den (ofJet c x) (ofJet c z)) :=
    ⟨⟨den (ofJet c x) (ofJet c z), ofJet c (inverseProduct c.q c.F c.R c.S c.N x z),
      by rw [_root_.mul_comm]; exact inv, inv⟩, rfl⟩
  have hX : den (ofJet c x) (ofJet c z) ^ 2 * ofJet c (addX c.q c.F c.R c.S c.N a x y z w) =
      numX (ofJet c (jetConst c.q c.F c.N a)) (ofJet c x) (ofJet c y) (ofJet c z) (ofJet c w) := by
    have e := of_jet_addX c a x y z w
    simp only at e
    rw [e]
    calc _ = (ofJet c (inverseProduct c.q c.F c.R c.S c.N x z) * den (ofJet c x) (ofJet c z)) ^ 2 *
            numX (ofJet c (jetConst c.q c.F c.N a)) (ofJet c x) (ofJet c y) (ofJet c z) (ofJet c w) := by
          ring
      _ = _ := by rw [inv, _root_.one_pow, _root_.one_mul]
  have hY : den (ofJet c x) (ofJet c z) ^ 3 * ofJet c (addY c.q c.F c.R c.S c.N a x y z w) =
      numY (ofJet c (jetConst c.q c.F c.N a)) (ofJet c x) (ofJet c y) (ofJet c z) (ofJet c w) := by
    have e := of_jet_addY c a x y z w
    simp only at e
    rw [e]
    calc _ = (ofJet c (inverseProduct c.q c.F c.R c.S c.N x z) * den (ofJet c x) (ofJet c z)) ^ 3 *
            numY (ofJet c (jetConst c.q c.F c.N a)) (ofJet c x) (ofJet c y) (ofJet c z) (ofJet c w) := by
          ring
      _ = _ := by rw [inv, _root_.one_pow, _root_.one_mul]
  exact ⟨curve_add h k unit hX hY, velocity_add hD h k u v unit hX hY⟩

#print axioms euler_derivation
#print axioms add_velocity

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
