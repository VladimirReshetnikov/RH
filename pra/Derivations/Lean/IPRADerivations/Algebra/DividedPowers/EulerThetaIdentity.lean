import IPRADerivations.Algebra.DividedPowers.EulerIdentity
import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # The Euler denominator in theta addition

Differentiate the common denominator along two points of speeds r
and s. The two Euler numerators for the sum and difference determine
the cleared second logarithmic derivative. Its first-order consequence
uses only multiplication, so it applies in the derivative table ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

open RationalMap (K)

variable {R : Type*} [CommRing R]

def denVelocity (a x y z w r s : R) :=
  -(r * (2 * y + a * x) * z + s * (2 * w + a * z) * x)

def denAcceleration (a x y z w r s : R) :=
  -(r ^ 2 * K a x * z + s ^ 2 * K a z * x +
    2 * r * s * (2 * y + a * x) * (2 * w + a * z))

theorem theta_numerators (a x y z w r s : R)
    (h : y ^ 2 + a * x * y = x + x ^ 3) (k : w ^ 2 + a * z * w = z + z ^ 3) :
    den x z * denAcceleration a x y z w r s - denVelocity a x y z w r s ^ 2 =
      (2 * r ^ 2 * x + 2 * s ^ 2 * z) * den x z ^ 2 -
        (r + s) ^ 2 * numX a x y z w - (r - s) ^ 2 * numX a x y z (-w - a * z) := by
  unfold den denAcceleration denVelocity K numX
  linear_combination -4 * r ^ 2 * z ^ 2 * h - 4 * s ^ 2 * x ^ 2 * k

/-- The common constant b in the four second logarithmic derivatives cancels. -/
theorem theta_denominator (a b x y z w r s X U : R)
    (h : y ^ 2 + a * x * y = x + x ^ 3) (k : w ^ 2 + a * z * w = z + z ^ 3)
    (plus : den x z ^ 2 * X = numX a x y z w)
    (minus : den x z ^ 2 * U = numX a x y z (-w - a * z)) :
    den x z * denAcceleration a x y z w r s - denVelocity a x y z w r s ^ 2 =
      -den x z ^ 2 * ((r + s) ^ 2 * (b + X) + (r - s) ^ 2 * (b + U) -
        2 * r ^ 2 * (b + x) - 2 * s ^ 2 * (b + z)) := by
  rw [theta_numerators a x y z w r s h k, ← plus, ← minus]
  ring

/-- A first-order equation for the error DQ + D′. -/
theorem theta_step (D dD ddD Q dQ : R) (h : D * ddD - dD ^ 2 = -D ^ 2 * dQ) :
    D * (dD * Q + D * dQ + ddD) = dD * (D * Q + dD) := by
  linear_combination h

theorem theta_denominator_step (a b x y z w r s X U Q dQ : R)
    (h : y ^ 2 + a * x * y = x + x ^ 3) (k : w ^ 2 + a * z * w = z + z ^ 3)
    (plus : den x z ^ 2 * X = numX a x y z w)
    (minus : den x z ^ 2 * U = numX a x y z (-w - a * z))
    (hq : dQ = (r + s) ^ 2 * (b + X) + (r - s) ^ 2 * (b + U) -
      2 * r ^ 2 * (b + x) - 2 * s ^ 2 * (b + z)) :
    let D := den x z
    let dD := denVelocity a x y z w r s
    let ddD := denAcceleration a x y z w r s
    D * (dD * Q + D * dQ + ddD) = dD * (D * Q + dD) := by
  rw [hq]
  exact theta_step _ _ _ _ _ (theta_denominator a b x y z w r s X U h k plus minus)

#print axioms theta_numerators
#print axioms theta_denominator
#print axioms theta_step
#print axioms theta_denominator_step

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
