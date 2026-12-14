import IPRADerivations.Algebra.DividedPowers.EulerExpressions
import IPRADerivations.Algebra.DividedPowers.EulerErrors

/-! # Differentiating the two cleared addition errors together

The first two points satisfy the cubic and move at speeds r and s.
The target point need only satisfy the differential equations
at speed r+s. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

open SeriesExpr

variable {T A : Type} [CommRing A]

theorem error_tangents (v d : T → A) (a x y z w X Y : T) (r s : A)
    (ha : d a = 0)
    (h : v y ^ 2 + v a * v x * v y = v x + v x ^ 3)
    (k : v w ^ 2 + v a * v z * v w = v z + v z ^ 3)
    (hx : d x = r * (2 * v y + v a * v x)) (hy : d y = r * (1 + 3 * v x ^ 2 - v a * v y))
    (hz : d z = s * (2 * v w + v a * v z)) (hw : d w = s * (1 + 3 * v z ^ 2 - v a * v w))
    (hX : d X = (r + s) * (2 * v Y + v a * v X))
    (hY : d Y = (r + s) * (1 + 3 * v X ^ 2 - v a * v Y))
    (ex : value v (xError a x y z w X) = 0) (ey : value v (yError a x y z w Y) = 0) :
    (1 - v x * v z) * tangent v d (xError a x y z w X) = 0 ∧
    (1 - v x * v z) * tangent v d (yError a x y z w Y) = 0 := by
  rw [value_xError, sub_eq_zero] at ex
  rw [value_yError, sub_eq_zero] at ey
  rw [tangent_xError v d _ _ _ _ _ _ ha, tangent_yError v d _ _ _ _ _ _ ha, hx, hy, hz, hw, hX, hY]
  exact ⟨error_X _ _ _ _ _ _ _ _ _ (derivative_X _ _ _ _ _ r s h k) ex ey,
    error_Y _ _ _ _ _ _ _ _ _ (derivative_Y _ _ _ _ _ r s h k) ex ey⟩

#print axioms error_tangents

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
