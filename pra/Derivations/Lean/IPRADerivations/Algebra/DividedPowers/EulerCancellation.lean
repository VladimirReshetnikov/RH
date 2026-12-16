import IPRADerivations.Algebra.DividedPowers.EulerIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Cancellation for the explicit addition law

For two points `P₁, P₂` of the translated cubic `y² + a x y = x + x³` in a
commutative ring, with the cleared addition `L² X = numX`, `L³ Y = numY` and
unit denominators, `(P₁ + P₂) + (−P₂) = P₁`, where `−(x, y) = (x, −y − a x)`.
Clearing the inner denominator turns both coordinates into polynomial
identities modulo the two curve equations (`cancel_x_polynomial`,
`cancel_y_polynomial`). Any characteristic. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

variable {A : Type*} [CommRing A]

theorem cancel_x_polynomial (a x1 y1 x2 y2 : A)
    (h1 : y1 ^ 2 + a * x1 * y1 = x1 + x1 ^ 3) (h2 : y2 ^ 2 + a * x2 * y2 = x2 + x2 ^ 3) :
    (den x1 x2)^4*x2 - (den x1 x2)^2*(numX a x1 y1 x2 y2)*a*y2 + (den x1 x2)^2*(numX a x1 y1 x2 y2)*x2^2 + (den x1 x2)^2*(numX a x1 y1 x2 y2) - (den x1 x2)*(numY a x1 y1 x2 y2)*a*x2 - 2*(den x1 x2)*(numY a x1 y1 x2 y2)*y2 + (numX a x1 y1 x2 y2)^2*x2 = x1 * (den x1 x2 ^ 2 - numX a x1 y1 x2 y2 * x2) ^ 2 := by
  unfold numX numY
  unfold den
  linear_combination (-a^2*x1*x2^4 + a^2*x2^3 - 4*a*x1*x2^3*y2 + 4*a*x2^2*y2 - 4*x1*x2^2*y2^2 + 4*x2*y2^2) * h1 + (a^2*x1^2*x2 - a^2*x1 - 2*x1^4*x2^2 + 8*x1^3*x2 + 2*x1^2*x2^2 - 6*x1^2 - 2) * h2

theorem cancel_y_polynomial (a x1 y1 x2 y2 : A)
    (h1 : y1 ^ 2 + a * x1 * y1 = x1 + x1 ^ 3) (h2 : y2 ^ 2 + a * x2 * y2 = x2 + x2 ^ 3) :
    -(den x1 x2)^7*a*x2 - (den x1 x2)^7*y2 - 3*(den x1 x2)^5*(numX a x1 y1 x2 y2)*x2*y2 + (den x1 x2)^4*(numY a x1 y1 x2 y2)*a^2*x2 + (den x1 x2)^4*(numY a x1 y1 x2 y2)*a*y2 + 3*(den x1 x2)^4*(numY a x1 y1 x2 y2)*x2^2 + (den x1 x2)^4*(numY a x1 y1 x2 y2) - (den x1 x2)^3*(numX a x1 y1 x2 y2)^2*a^2*x2*y2 + (den x1 x2)^3*(numX a x1 y1 x2 y2)^2*a*x2^3 - 3*(den x1 x2)^3*(numX a x1 y1 x2 y2)^2*y2 - (den x1 x2)^2*(numY a x1 y1 x2 y2)*(numX a x1 y1 x2 y2)*a*x2*y2 + (den x1 x2)^2*(numY a x1 y1 x2 y2)*(numX a x1 y1 x2 y2)*x2^3 + 3*(den x1 x2)^2*(numY a x1 y1 x2 y2)*(numX a x1 y1 x2 y2)*x2 - (den x1 x2)*(numX a x1 y1 x2 y2)^3*x2*y2 = y1 * (den x1 x2 ^ 2 - numX a x1 y1 x2 y2 * x2) ^ 3 * den x1 x2 := by
  unfold numX numY
  unfold den
  linear_combination (-a^5*x1^3*x2^7 + a^5*x1^2*x2^6 - 3*a^4*x1^3*x2^6*y2 - 2*a^4*x1^2*x2^7*y1 + 4*a^4*x1^2*x2^5*y2 + 2*a^4*x1*x2^6*y1 - a^4*x2^3*y2 - a^3*x1^4*x2^7 - 3*a^3*x1^3*x2^8 - 5*a^3*x1^3*x2^6 - 2*a^3*x1^3*x2^5*y2^2 - 9*a^3*x1^2*x2^6*y1*y2 + 6*a^3*x1^2*x2^5 + 7*a^3*x1^2*x2^4*y2^2 - a^3*x1*x2^7*y1^2 + 2*a^3*x1*x2^6 + 10*a^3*x1*x2^5*y1*y2 - 2*a^3*x1*x2^3*y2^2 + a^3*x2^6*y1^2 + a^3*x2^5 - a^3*x2^4*y1*y2 - 3*a^3*x2^2*y2^2 - 6*a^2*x1^4*x2^6*y2 - 8*a^2*x1^3*x2^7*y2 - 3*a^2*x1^2*x2^8*y1 - 9*a^2*x1^2*x2^6*y1 + a^2*x1^2*x2^6*y2 - 12*a^2*x1^2*x2^5*y1*y2^2 - a^2*x1^2*x2^4*y2 + 8*a^2*x1^2*x2^3*y2^3 - 6*a^2*x1*x2^6*y1^2*y2 + 12*a^2*x1*x2^5*y1 + 10*a^2*x1*x2^5*y2 + 18*a^2*x1*x2^4*y1*y2^2 + 14*a^2*x1*x2^3*y2 - 6*a^2*x1*x2^2*y2^3 + 3*a^2*x2^6*y1 + 6*a^2*x2^5*y1^2*y2 - 3*a^2*x2^4*y1 - 3*a^2*x2^4*y2 - 6*a^2*x2^3*y1*y2^2 - 7*a^2*x2^2*y2 - 2*a^2*x2*y2^3 - 12*a*x1^4*x2^5*y2^2 - 2*a*x1^3*x2^9 - 12*a*x1^3*x2^7 - 4*a*x1^3*x2^6*y2^2 - 18*a*x1^3*x2^5 + 36*a*x1^3*x2^4*y2^2 - 2*a*x1^2*x2^8 - 12*a*x1^2*x2^7*y1*y2 + 4*a*x1^2*x2^6 - 36*a*x1^2*x2^5*y1*y2 + 4*a*x1^2*x2^5*y2^2 - 4*a*x1^2*x2^4*y1*y2^3 + 30*a*x1^2*x2^4 - 44*a*x1^2*x2^3*y2^2 + 4*a*x1^2*x2^2*y2^4 - 2*a*x1*x2^7 - 12*a*x1*x2^5*y1^2*y2^2 + 4*a*x1*x2^5 + 48*a*x1*x2^4*y1*y2 + 16*a*x1*x2^4*y2^2 + 16*a*x1*x2^3*y1*y2^3 - 18*a*x1*x2^3 + 40*a*x1*x2^2*y2^2 - 4*a*x1*x2*y2^4 + 6*a*x2^6 + 12*a*x2^5*y1*y2 + 12*a*x2^4*y1^2*y2^2 + 4*a*x2^4 - 12*a*x2^3*y1*y2 - 16*a*x2^3*y2^2 - 12*a*x2^2*y1*y2^3 + 6*a*x2^2 - 20*a*x2*y2^2 - 8*x1^4*x2^4*y2^3 - 4*x1^3*x2^8*y2 - 24*x1^3*x2^6*y2 - 36*x1^3*x2^4*y2 + 32*x1^3*x2^3*y2^3 - 4*x1^2*x2^7*y2 - 12*x1^2*x2^6*y1*y2^2 + 8*x1^2*x2^5*y2 - 36*x1^2*x2^4*y1*y2^2 + 4*x1^2*x2^4*y2^3 + 60*x1^2*x2^3*y2 - 36*x1^2*x2^2*y2^3 - 4*x1*x2^6*y2 - 8*x1*x2^4*y1^2*y2^3 + 8*x1*x2^4*y2 + 48*x1*x2^3*y1*y2^2 + 8*x1*x2^3*y2^3 + 8*x1*x2^2*y1*y2^4 - 36*x1*x2^2*y2 + 24*x1*x2*y2^3 + 12*x2^5*y2 + 12*x2^4*y1*y2^2 + 8*x2^3*y1^2*y2^3 + 8*x2^3*y2 - 12*x2^2*y1*y2^2 - 12*x2^2*y2^3 - 8*x2*y1*y2^4 + 12*x2*y2 - 12*y2^3) * h1 + (a^5*x1^3*x2^3 - a^5*x1^2*x2^2 + a^4*x1^4*x2^3*y2 + a^4*x1^2*x2^3*y1 - a^4*x1^2*x2*y2 - a^4*x1*x2^2*y1 - a^3*x1^6*x2^5 + 4*a^3*x1^5*x2^4 - a^3*x1^4*x2^5 - 2*a^3*x1^4*x2^3 + a^3*x1^4*x2^2*y2^2 + 6*a^3*x1^3*x2^4 + a^3*x1^3*x2^3*y1*y2 + 3*a^3*x1^3*x2^2 - a^3*x1^3*x2*y2^2 - 2*a^3*x1^2*x2^3 - 4*a^3*x1^2*x2 - 3*a^3*x1*x2^2 - a^3*x1*x2*y1*y2 - a^2*x1^6*x2^4*y2 - a^2*x1^5*x2^5*y1 + 9*a^2*x1^5*x2^3*y2 + 3*a^2*x1^4*x2^4*y1 - 6*a^2*x1^4*x2^2*y2 - a^2*x1^3*x2^5*y1 + a^2*x1^3*x2^3*y1 + 9*a^2*x1^3*x2^3*y2 + 2*a^2*x1^3*x2^2*y1*y2^2 + a^2*x1^3*x2*y2 + 6*a^2*x1^2*x2^4*y1 - 2*a^2*x1^2*x2^2*y1 - 6*a^2*x1^2*x2^2*y2 - 2*a^2*x1^2*x2*y1*y2^2 - 3*a^2*x1^2*y2 - 3*a^2*x1*x2^3*y1 - 3*a^2*x1*x2*y2 - 2*a^2*x2^2*y1 - a^2*y1 - 4*a*x1^7*x2^5 - a*x1^6*x2^6 + 13*a*x1^6*x2^4 - 4*a*x1^5*x2^5 + 2*a*x1^5*x2^4*y1*y2 - 12*a*x1^5*x2^3 + 4*a*x1^5*x2^2*y2^2 - a*x1^4*x2^6 + 31*a*x1^4*x2^4 - 2*a*x1^4*x2^3*y1*y2 + 10*a*x1^4*x2^2 - 4*a*x1^4*x2*y2^2 + 4*a*x1^3*x2^5 - 2*a*x1^3*x2^4*y1*y2 - 36*a*x1^3*x2^3 + 6*a*x1^3*x2^2*y1*y2 + 4*a*x1^3*x2^2*y2^2 - 4*a*x1^3*x2 + 6*a*x1^2*x2^4 + 10*a*x1^2*x2^3*y1*y2 + 25*a*x1^2*x2^2 - 6*a*x1^2*x2*y1*y2 - 4*a*x1^2*x2*y2^2 - 3*a*x1^2 - 8*a*x1*x2^3 - 6*a*x1*x2^2*y1*y2 - 16*a*x1*x2 - a*x2^2 - 2*a*x2*y1*y2 + a - 8*x1^7*x2^4*y2 + 32*x1^6*x2^3*y2 - 4*x1^5*x2^6*y1 - 12*x1^5*x2^4*y1 - 4*x1^5*x2^4*y2 - 36*x1^5*x2^2*y2 + 4*x1^4*x2^5*y1 + 44*x1^4*x2^3*y1 + 40*x1^4*x2^3*y2 + 8*x1^4*x2^2*y1*y2^2 + 24*x1^4*x2*y2 + 24*x1^3*x2^4*y1 + 4*x1^3*x2^4*y2 - 56*x1^3*x2^2*y1 - 48*x1^3*x2^2*y2 - 8*x1^3*x2*y1*y2^2 - 12*x1^3*y2 + 4*x1^2*x2^5*y1 - 40*x1^2*x2^3*y1 + 8*x1^2*x2^3*y2 + 8*x1^2*x2^2*y1*y2^2 + 36*x1^2*x2*y1 + 24*x1^2*x2*y2 + 28*x1*x2^2*y1 - 12*x1*x2^2*y2 - 8*x1*x2*y1*y2^2 - 12*x1*y1 - 12*x1*y2 - 4*x2^3*y1 - 12*x2*y1) * h2

/-- `(P₁ + P₂) + (−P₂) = P₁` for the explicit addition law. -/
theorem add_cancel {a x1 y1 x2 y2 X Y X' Y' : A}
    (h1 : y1 ^ 2 + a * x1 * y1 = x1 + x1 ^ 3) (h2 : y2 ^ 2 + a * x2 * y2 = x2 + x2 ^ 3)
    (u : IsUnit (den x1 x2)) (u' : IsUnit (den X x2))
    (hX : den x1 x2 ^ 2 * X = numX a x1 y1 x2 y2) (hY : den x1 x2 ^ 3 * Y = numY a x1 y1 x2 y2)
    (hX' : den X x2 ^ 2 * X' = numX a X Y x2 (-y2 - a * x2))
    (hY' : den X x2 ^ 3 * Y' = numY a X Y x2 (-y2 - a * x2)) :
    X' = x1 ∧ Y' = y1 := by
  have kx := cancel_x_polynomial a x1 y1 x2 y2 h1 h2
  have ky := cancel_y_polynomial a x1 y1 x2 y2 h1 h2
  set D := den x1 x2
  set N := numX a x1 y1 x2 y2
  set M := numY a x1 y1 x2 y2
  have eX : D ^ 4 * numX a X Y x2 (-y2 - a * x2) = D^4*x2 - D^2*(D ^ 2 * X)*a*y2 + D^2*(D ^ 2 * X)*x2^2 + D^2*(D ^ 2 * X) - D*(D ^ 3 * Y)*a*x2 - 2*D*(D ^ 3 * Y)*y2 + (D ^ 2 * X)^2*x2 := by
    unfold numX; ring
  have eY : D ^ 7 * numY a X Y x2 (-y2 - a * x2) = -D^7*a*x2 - D^7*y2 - 3*D^5*(D ^ 2 * X)*x2*y2 + D^4*(D ^ 3 * Y)*a^2*x2 + D^4*(D ^ 3 * Y)*a*y2 + 3*D^4*(D ^ 3 * Y)*x2^2 + D^4*(D ^ 3 * Y) - D^3*(D ^ 2 * X)^2*a^2*x2*y2 + D^3*(D ^ 2 * X)^2*a*x2^3 - 3*D^3*(D ^ 2 * X)^2*y2 - D^2*(D ^ 3 * Y)*(D ^ 2 * X)*a*x2*y2 + D^2*(D ^ 3 * Y)*(D ^ 2 * X)*x2^3 + 3*D^2*(D ^ 3 * Y)*(D ^ 2 * X)*x2 - D*(D ^ 2 * X)^3*x2*y2 := by
    unfold numY; unfold den; ring
  rw [hX, hY] at eX eY
  have g : D ^ 2 * den X x2 = D ^ 2 - (D ^ 2 * X) * x2 := by unfold den; ring
  rw [hX] at g
  have cx : X' * (D ^ 2 - N * x2) ^ 2 = D^4*x2 - D^2*N*a*y2 + D^2*N*x2^2 + D^2*N - D*M*a*x2 - 2*D*M*y2 + N^2*x2 := by
    rw [← g, ← eX, ← hX']; ring
  have cy : Y' * (D ^ 2 - N * x2) ^ 3 * D = -D^7*a*x2 - D^7*y2 - 3*D^5*N*x2*y2 + D^4*M*a^2*x2 + D^4*M*a*y2 + 3*D^4*M*x2^2 + D^4*M - D^3*N^2*a^2*x2*y2 + D^3*N^2*a*x2^3 - 3*D^3*N^2*y2 - D^2*M*N*a*x2*y2 + D^2*M*N*x2^3 + 3*D^2*M*N*x2 - D*N^3*x2*y2 := by
    rw [← g, ← eY, ← hY']; ring
  have unit : IsUnit (D ^ 2 - N * x2) := by rw [← g]; exact (u.pow 2).mul u'
  constructor
  · exact (unit.pow 2).mul_right_cancel (cx.trans kx)
  · refine ((unit.pow 3).mul u).mul_right_cancel ?_
    rw [← mul_assoc, ← mul_assoc]
    exact cy.trans (ky.trans (by ring))

#print axioms cancel_x_polynomial
#print axioms cancel_y_polynomial
#print axioms add_cancel

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
