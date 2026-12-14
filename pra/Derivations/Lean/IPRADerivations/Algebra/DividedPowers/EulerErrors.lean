import IPRADerivations.Algebra.DividedPowers.EulerIdentity

/-! # Differential equations for the errors in the two addition formulas

Once the two formulas hold, the derivatives of the two errors
vanish after multiplication by the common denominator. For tables,
these hypotheses will hold at the preceding precision. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

variable {A : Type*} [CommRing A]

theorem error_X (a u L dL E dE G X Y : A)
    (e : L * dE - 2 * dL * E = u * (2 * G + a * L * E))
    (hx : L ^ 2 * X = E) (hy : L ^ 3 * Y = G) :
    L * (2 * L * dL * X + L ^ 2 * (u * (2 * Y + a * X)) - dE) = 0 := by
  rw [← hx, ← hy] at e
  linear_combination -e

theorem error_Y (a u L dL E G dG X Y : A)
    (e : L * dG - 3 * dL * G = u * (L ^ 4 + 3 * E ^ 2 - a * L * G))
    (hx : L ^ 2 * X = E) (hy : L ^ 3 * Y = G) :
    L * (3 * L ^ 2 * dL * Y + L ^ 3 * (u * (1 + 3 * X ^ 2 - a * Y)) - dG) = 0 := by
  rw [← hx, ← hy] at e
  linear_combination -e

#print axioms error_X
#print axioms error_Y

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
