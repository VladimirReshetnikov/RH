import IPRADerivations.Algebra.DividedPowers.EulerAssociativity
import IPRADerivations.Algebra.DividedPowers.EulerCancellation
import IPRADerivations.Algebra.DividedPowers.EulerVelocityAddition

/-! # The second coordinate of associativity, up to the factor `η(C)`

For points `A, B, C` of the translated cubic `y² + a x y = x + x³`, put
`R = (A + B) + C` and `R' = A + (B + C)`, with `η(x, y) = 2y + a x`. The first
coordinates agree (`add_assoc_x`). Subtracting `C` gives `A + B` on both sides,
on the left by cancellation, on the right by cancellation inside the
first-coordinate associativity for `(A, B + C, −C)`. The sum and difference
formulas

  `numX(x, y, z, w) + numX(x, y, z, −w − a z) = 2(1 + x z)(x + z) + a² x z`,
  `numX(x, y, z, w) − numX(x, y, z, −w − a z) = η(x, y) · η(z, w)`

then give `η(R) · η(C) = η(R') · η(C)`. No associativity certificate for the
second coordinate is needed. Any characteristic. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

variable {A : Type*} [CommRing A]

/-- A cleared sum exists when the denominator is a unit. -/
theorem exists_sum {a x y z w : A} (u : IsUnit (den x z)) :
    ∃ X Y : A, den x z ^ 2 * X = numX a x y z w ∧ den x z ^ 3 * Y = numY a x y z w := by
  refine ⟨(↑u.unit⁻¹ : A) ^ 2 * numX a x y z w, (↑u.unit⁻¹ : A) ^ 3 * numY a x y z w, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, one_mul]
  · rw [← mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, one_mul]

/-- Associativity: equal first coordinates, and equal second coordinates up to `η(C)`. -/
theorem add_assoc_eta {a x1 y1 x2 y2 x3 y3 X12 Y12 X23 Y23 XL YL XR YR : A}
    (h1 : y1 ^ 2 + a * x1 * y1 = x1 + x1 ^ 3) (h2 : y2 ^ 2 + a * x2 * y2 = x2 + x2 ^ 3)
    (h3 : y3 ^ 2 + a * x3 * y3 = x3 + x3 ^ 3)
    (u12 : IsUnit (den x1 x2)) (u23 : IsUnit (den x2 x3))
    (uL : IsUnit (den X12 x3)) (uR : IsUnit (den x1 X23))
    (uLm : IsUnit (den XL x3)) (uRm : IsUnit (den XR x3)) (ub : IsUnit (den X23 x3))
    (hX12 : den x1 x2 ^ 2 * X12 = numX a x1 y1 x2 y2) (hY12 : den x1 x2 ^ 3 * Y12 = numY a x1 y1 x2 y2)
    (hX23 : den x2 x3 ^ 2 * X23 = numX a x2 y2 x3 y3) (hY23 : den x2 x3 ^ 3 * Y23 = numY a x2 y2 x3 y3)
    (hL : den X12 x3 ^ 2 * XL = numX a X12 Y12 x3 y3) (hYL : den X12 x3 ^ 3 * YL = numY a X12 Y12 x3 y3)
    (hR : den x1 X23 ^ 2 * XR = numX a x1 y1 X23 Y23) (hYR : den x1 X23 ^ 3 * YR = numY a x1 y1 X23 Y23) :
    XL = XR ∧ (2 * YL + a * XL) * (2 * y3 + a * x3) = (2 * YR + a * XR) * (2 * y3 + a * x3) := by
  have c12 := curve_add h1 h2 u12 hX12 hY12
  have c23 := curve_add h2 h3 u23 hX23 hY23
  have hn : (-y3 - a * x3) ^ 2 + a * x3 * (-y3 - a * x3) = x3 + x3 ^ 3 := by linear_combination h3
  have XLR := add_assoc_x h1 h2 h3 u12 u23 uL uR hX12 hY12 hX23 hY23 hL hR
  -- `R − C = A + B`
  obtain ⟨Xm, Ym, hXm, hYm⟩ := exists_sum (a := a) (y := YL) (w := -y3 - a * x3) uLm
  have m1 := (add_cancel c12 h3 uL uLm hL hYL hXm hYm).1
  -- `(B + C) − C = B`
  obtain ⟨Xb, Yb, hXb, hYb⟩ := exists_sum (a := a) (y := Y23) (w := -y3 - a * x3) ub
  obtain ⟨bx, bw⟩ := add_cancel h2 h3 u23 ub hX23 hY23 hXb hYb
  -- `R' − C = A + ((B + C) − C) = A + B`
  obtain ⟨Xm', Ym', hXm', hYm'⟩ := exists_sum (a := a) (y := YR) (w := -y3 - a * x3) uRm
  have ub' : IsUnit (den x1 Xb) := by rw [bx]; exact u12
  have hAB : den x1 Xb ^ 2 * X12 = numX a x1 y1 Xb Yb := by rw [bx, bw]; exact hX12
  have m2 := add_assoc_x h1 c23 hn uR ub uRm ub' hR hYR hXb hYb hXm' hAB
  have eqm : Xm = Xm' := m1.trans m2.symm
  have e1 : (2 * YL + a * XL) * (2 * y3 + a * x3) =
      (2 * ((1 + XL * x3) * (XL + x3)) + a ^ 2 * (XL * x3)) - 2 * (den XL x3 ^ 2 * Xm) := by
    rw [hXm]; unfold numX; ring
  have e2 : (2 * YR + a * XR) * (2 * y3 + a * x3) =
      (2 * ((1 + XR * x3) * (XR + x3)) + a ^ 2 * (XR * x3)) - 2 * (den XR x3 ^ 2 * Xm') := by
    rw [hXm']; unfold numX; ring
  refine ⟨XLR, ?_⟩
  rw [e1, e2, XLR, eqm]

#print axioms exists_sum
#print axioms add_assoc_eta

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
