import IPRADerivations.Algebra.DividedPowers.EulerIdentity

/-! # Kummer addition and doubling for the translated cubic

The opposite of (z,w) is (z,−w−az). Multiply the first-coordinate
formulas for the sum and the difference to eliminate both second
coordinates. The numerator identities are polynomial identities
over any commutative ring. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

variable {A : Type*} [CommRing A]

theorem kummer_product_error (a x y z w : A) :
    numX a x y z w * numX a x y z (-w - a * z) - (x - z) ^ 2 * den x z ^ 2 =
      -(2 * w + a * z) ^ 2 * (y ^ 2 + a * x * y - (x + x ^ 3)) -
        (a ^ 2 * x ^ 2 + 4 * x + 4 * x ^ 3) * (w ^ 2 + a * z * w - (z + z ^ 3)) := by
  unfold numX den
  linear_combination

theorem kummer_double_error (a x y : A) :
    numX a x y x y - (4 * x * (1 + x ^ 2) + a ^ 2 * x ^ 2) =
      2 * (y ^ 2 + a * x * y - (x + x ^ 3)) := by
  unfold numX
  linear_combination

theorem kummer_product (a x y z w : A)
    (h : y ^ 2 + a * x * y = x + x ^ 3) (k : w ^ 2 + a * z * w = z + z ^ 3) :
    numX a x y z w * numX a x y z (-w - a * z) = (x - z) ^ 2 * den x z ^ 2 := by
  apply sub_eq_zero.mp
  rw [kummer_product_error, h, k, sub_self, sub_self, mul_zero, mul_zero, sub_self]

theorem kummer_double (a x y : A) (h : y ^ 2 + a * x * y = x + x ^ 3) :
    numX a x y x y = 4 * x * (1 + x ^ 2) + a ^ 2 * x ^ 2 := by
  apply sub_eq_zero.mp
  rw [kummer_double_error, h, sub_self, mul_zero]

/-- If U and V are the first coordinates of the sum and the difference,
their product satisfies a relation involving only x and z. -/
theorem kummer_addition (a x y z w u U V : A)
    (h : y ^ 2 + a * x * y = x + x ^ 3) (k : w ^ 2 + a * z * w = z + z ^ 3)
    (inv : den x z * u = 1)
    (plus : den x z ^ 2 * U = numX a x y z w)
    (minus : den x z ^ 2 * V = numX a x y z (-w - a * z)) :
    den x z ^ 2 * (U * V) = (x - z) ^ 2 := by
  have prod := kummer_product a x y z w h k
  rw [← plus, ← minus] at prod
  calc
    _ = (den x z * u) ^ 2 * (den x z ^ 2 * (U * V)) := by rw [inv, one_pow, one_mul]
    _ = (den x z * u) ^ 2 * (x - z) ^ 2 := by linear_combination u ^ 2 * prod
    _ = _ := by rw [inv, one_pow, one_mul]

#print axioms kummer_product_error
#print axioms kummer_double_error
#print axioms kummer_product
#print axioms kummer_double
#print axioms kummer_addition

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
