import IPRADerivations.Algebra.DividedPowers.EulerIdentity
import IPRADerivations.Algebra.DividedPowers.KummerHomogeneous

/-! # Kummer's relation for the explicit addition law

For points `Q = (x, y)` and `S = (z, w)` of the translated cubic
`y² + a x y = x + x³` in a commutative ring, with `L = 1 − x z` a unit, the first
coordinates `X₊` of `Q + S` and `X₋` of `Q + (−S)`, `−(z, w) = (z, −w − a z)`,
satisfy

  `L² (X₊ + X₋) = middle a x z`,   `L² X₊ X₋ = (x − z)²`,

so `X₊` is a root of `relation a x z` (`Kummer.relation`). For `S = Q` the second
root is `X₋ = 0`, which gives the doubling formula `L² X₊ = middle a x x`. These
are the inputs of the binary Kummer recursion for the numerator of the
multiplication map. Any characteristic. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

open LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer (middle relation)

variable {A : Type*} [CommRing A]

/-- The sum formula: a ring identity of the numerators. -/
theorem kummer_sum (a x y z w : A) :
    numX a x y z w + numX a x y z (-w - a * z) = middle a x z := by
  unfold numX middle; ring

/-- The product formula, modulo the two curve equations. -/
theorem kummer_product (a x y z w : A)
    (h1 : y ^ 2 + a * x * y = x + x ^ 3) (h2 : w ^ 2 + a * z * w = z + z ^ 3) :
    numX a x y z w * numX a x y z (-w - a * z) = den x z ^ 2 * (x - z) ^ 2 := by
  unfold numX den
  linear_combination (-(a ^ 2 * z ^ 2 + 4 * a * w * z + 4 * w ^ 2)) * h1 +
    (-(a ^ 2 * x ^ 2 + 4 * x ^ 3 + 4 * x)) * h2

/-- `Q + (−Q)` has first coordinate zero. -/
theorem numX_opposite (a x y : A) (h : y ^ 2 + a * x * y = x + x ^ 3) :
    numX a x y x (-y - a * x) = 0 := by
  unfold numX
  linear_combination (-2 : A) * h

/-- The first coordinates of `Q + S` and `Q − S` are the two roots of Kummer's relation. -/
theorem kummer_roots {a x y z w Xp Xm : A}
    (h1 : y ^ 2 + a * x * y = x + x ^ 3) (h2 : w ^ 2 + a * z * w = z + z ^ 3)
    (u : IsUnit (den x z))
    (hp : den x z ^ 2 * Xp = numX a x y z w) (hm : den x z ^ 2 * Xm = numX a x y z (-w - a * z)) :
    den x z ^ 2 * (Xp + Xm) = middle a x z ∧ den x z ^ 2 * (Xp * Xm) = (x - z) ^ 2 := by
  refine ⟨by rw [mul_add, hp, hm]; exact kummer_sum a x y z w, ?_⟩
  refine (u.pow 2).mul_left_cancel ?_
  calc den x z ^ 2 * (den x z ^ 2 * (Xp * Xm)) = (den x z ^ 2 * Xp) * (den x z ^ 2 * Xm) := by ring
    _ = den x z ^ 2 * (x - z) ^ 2 := by rw [hp, hm]; exact kummer_product a x y z w h1 h2

/-- `X₊` is a root of `relation a x z`. -/
theorem kummer_relation_root {a x y z w Xp Xm : A}
    (h1 : y ^ 2 + a * x * y = x + x ^ 3) (h2 : w ^ 2 + a * z * w = z + z ^ 3)
    (u : IsUnit (den x z))
    (hp : den x z ^ 2 * Xp = numX a x y z w) (hm : den x z ^ 2 * Xm = numX a x y z (-w - a * z)) :
    relation a x z Xp = 0 := by
  obtain ⟨s, t⟩ := kummer_roots h1 h2 u hp hm
  unfold relation
  unfold den at s t
  linear_combination Xp * s - t

/-- The doubling formula: `L² X₊ = middle a x x` for `X₊` the first coordinate of `Q + Q`. -/
theorem kummer_double {a x y Xp : A} (h : y ^ 2 + a * x * y = x + x ^ 3)
    (hp : den x x ^ 2 * Xp = numX a x y x y) :
    den x x ^ 2 * Xp = middle a x x := by
  rw [hp, ← kummer_sum a x y x y, numX_opposite a x y h, add_zero]

#print axioms kummer_roots
#print axioms kummer_relation_root
#print axioms kummer_double

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
