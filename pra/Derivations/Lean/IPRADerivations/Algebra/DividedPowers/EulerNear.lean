import IPRADerivations.Algebra.DividedPowers.EulerSecondCoordinate

/-! # Associativity up to `τ`-torsion in the second coordinate

Fix `τ` in a commutative ring and call points `(x, y)`, `(x', y')` *near* when
`x = x'` and `τ (y − y') = 0`. The cleared sums `numX`, `numY` are linear in the
second coordinate `y` of the first point, with coefficients `2w + a z` and a
polynomial. So adding a point `(z, w)` with coordinates in `τ A` preserves
nearness (`near_add`), and so does subtracting a near pair from a point with
coordinates in `τ A` (`near_sub`). If the third point has `η = 2w + a z = τ v`
with `v` and `2` units, then `(A + B) + C` and `A + (B + C)` are near
(`near_assoc`, from `add_assoc_eta`).

For the formal point of the jet ring, `τ` is the indeterminate `T`, so the point
iteration becomes additive in the first coordinate exactly, with no loss of
precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

variable {A : Type*} [CommRing A]

theorem numX_comm (a x y z w : A) : numX a x y z w = numX a z w x y := by unfold numX; ring

theorem numY_comm (a x y z w : A) : numY a x y z w = numY a z w x y := by unfold numY den; ring

theorem den_comm (x z : A) : den x z = den z x := by unfold den; ring

/-- Adding a point with coordinates in `τ A` preserves nearness. -/
theorem near_add {a τ x y y' z w z₁ w₁ X Y X' Y' : A}
    (hz : z = τ * z₁) (hw : w = τ * w₁) (near : τ * (y - y') = 0) (u : IsUnit (den x z))
    (hX : den x z ^ 2 * X = numX a x y z w) (hY : den x z ^ 3 * Y = numY a x y z w)
    (hX' : den x z ^ 2 * X' = numX a x y' z w) (hY' : den x z ^ 3 * Y' = numY a x y' z w) :
    X = X' ∧ τ * (Y - Y') = 0 := by
  constructor
  · have e : den x z ^ 2 * (X - X') = (τ * (y - y')) * (2 * w₁ + a * z₁) := by
      rw [mul_sub, hX, hX']; unfold numX; rw [hz, hw]; ring
    rw [near, zero_mul] at e
    exact sub_eq_zero.mp ((u.pow 2).mul_left_cancel (e.trans (mul_zero _).symm))
  · have e : den x z ^ 3 * (τ * (Y - Y')) = (τ * (y - y')) *
        (den x z * ((1 + x * z) - a * w) + ((3 + x * z) * (x + z) + a ^ 2 * (x * z)) * z) := by
      have h : den x z ^ 3 * (Y - Y') = numY a x y z w - numY a x y' z w := by rw [mul_sub, hY, hY']
      calc den x z ^ 3 * (τ * (Y - Y')) = τ * (numY a x y z w - numY a x y' z w) := by rw [← h]; ring
        _ = _ := by unfold numY; ring
    rw [near, zero_mul] at e
    exact (u.pow 3).mul_left_cancel (e.trans (mul_zero _).symm)

/-- Subtracting a near pair from a point with coordinates in `τ A` gives the same first coordinate. -/
theorem near_sub {a τ x y x₁ y₁ z w w' X X' : A}
    (hx : x = τ * x₁) (hy : y = τ * y₁) (near : τ * (w - w') = 0) (u : IsUnit (den x z))
    (hX : den x z ^ 2 * X = numX a x y z (-w - a * z))
    (hX' : den x z ^ 2 * X' = numX a x y z (-w' - a * z)) : X = X' := by
  have e : den x z ^ 2 * (X - X') = -((τ * (w - w')) * (2 * y₁ + a * x₁)) := by
    rw [mul_sub, hX, hX']; unfold numX; rw [hx, hy]; ring
  rw [near, zero_mul, neg_zero] at e
  exact sub_eq_zero.mp ((u.pow 2).mul_left_cancel (e.trans (mul_zero _).symm))

/-- Associativity up to nearness, when `η` of the third point is `τ` times a unit. -/
theorem near_assoc {a τ v x1 y1 x2 y2 x3 y3 X12 Y12 X23 Y23 XL YL XR YR : A}
    (two : IsUnit (2 : A)) (hv : IsUnit v) (eta : 2 * y3 + a * x3 = τ * v)
    (h1 : y1 ^ 2 + a * x1 * y1 = x1 + x1 ^ 3) (h2 : y2 ^ 2 + a * x2 * y2 = x2 + x2 ^ 3)
    (h3 : y3 ^ 2 + a * x3 * y3 = x3 + x3 ^ 3)
    (u12 : IsUnit (den x1 x2)) (u23 : IsUnit (den x2 x3))
    (uL : IsUnit (den X12 x3)) (uR : IsUnit (den x1 X23))
    (uLm : IsUnit (den XL x3)) (uRm : IsUnit (den XR x3)) (ub : IsUnit (den X23 x3))
    (hX12 : den x1 x2 ^ 2 * X12 = numX a x1 y1 x2 y2) (hY12 : den x1 x2 ^ 3 * Y12 = numY a x1 y1 x2 y2)
    (hX23 : den x2 x3 ^ 2 * X23 = numX a x2 y2 x3 y3) (hY23 : den x2 x3 ^ 3 * Y23 = numY a x2 y2 x3 y3)
    (hL : den X12 x3 ^ 2 * XL = numX a X12 Y12 x3 y3) (hYL : den X12 x3 ^ 3 * YL = numY a X12 Y12 x3 y3)
    (hR : den x1 X23 ^ 2 * XR = numX a x1 y1 X23 Y23) (hYR : den x1 X23 ^ 3 * YR = numY a x1 y1 X23 Y23) :
    XL = XR ∧ τ * (YL - YR) = 0 := by
  obtain ⟨XLR, e⟩ := add_assoc_eta h1 h2 h3 u12 u23 uL uR uLm uRm ub hX12 hY12 hX23 hY23 hL hYL hR hYR
  refine ⟨XLR, ?_⟩
  rw [eta, XLR] at e
  have k : (2 * v) * (τ * (YL - YR)) = 0 := by linear_combination e
  exact (two.mul hv).mul_left_cancel (k.trans (mul_zero _).symm)

#print axioms near_add
#print axioms near_sub
#print axioms near_assoc

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
