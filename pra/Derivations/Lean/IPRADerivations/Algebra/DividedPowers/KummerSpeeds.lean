import IPRADerivations.Algebra.DividedPowers.KummerRelation
import Mathlib.Algebra.Ring.Parity

/-! # Possible speeds of a third coordinate on the Kummer line

Scale the three differentiated terms by the partial derivatives.
The discriminant identity puts the first two squares over the same
factor. Their sum has one of two possible squares, even when the
third coordinate is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

variable {R : Type*} [CommRing R] [IsDomain R]

theorem sum_squares {s t x y m n : R} (hs : s ≠ 0) (hm : m ≠ 0)
    (hx : s*x^2 = m^2*t) (hy : s*y^2 = n^2*t) :
    s*(x+y)^2 = (m+n)^2*t ∨ s*(x+y)^2 = (m-n)^2*t := by
  have eq : (m*y)^2 = (n*x)^2 := by
    apply mul_left_cancel₀ hs
    rw [mul_pow, mul_pow, mul_left_comm s, hy, mul_left_comm s, hx]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with pos | neg
  · left
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [mul_left_comm, ← mul_pow, mul_add, pos, ← add_mul, mul_pow, mul_left_comm s, hx]
    ring
  · right
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [mul_left_comm, ← mul_pow, mul_add, neg, ← sub_eq_add_neg, ← sub_mul, mul_pow,
      mul_left_comm s, hx]
    ring

theorem speed_cases {s a x y z dx dy dz m n : R}
    (hs : s ≠ 0) (hx : H a x ≠ 0) (hy : H a y ≠ 0) (hm : m ≠ 0)
    (px : s * dx^2 = m^2 * H a x) (py : s * dy^2 = n^2 * H a y)
    (rel : relation a x y z = 0)
    (diff : partialZ a y z x * dx + partialZ a z x y * dy + partialZ a x y z * dz = 0) :
    s * dz^2 = (m+n)^2 * H a z ∨ s * dz^2 = (m-n)^2 * H a z := by
  have rx : relation a y z x = 0 := (rotate ..).symm.trans rel
  have ry : relation a z x y = 0 := (rotate ..).symm.trans rx
  have X : s * (partialZ a y z x * dx)^2 = m^2 * (H a x * H a y * H a z) := by
    rw [mul_pow, mul_left_comm, px, partial_sq rx]
    ring
  have Y : s * (partialZ a z x y * dy)^2 = n^2 * (H a x * H a y * H a z) := by
    rw [mul_pow, mul_left_comm, py, partial_sq ry]
    ring
  have cases := sum_squares hs hm X Y
  rw [eq_neg_of_add_eq_zero_left diff, neg_sq, mul_pow, partial_sq rel] at cases
  rcases cases with h | h
  · left
    apply mul_left_cancel₀ (mul_ne_zero hx hy)
    linear_combination h
  · right
    apply mul_left_cancel₀ (mul_ne_zero hx hy)
    linear_combination h

#print axioms sum_squares
#print axioms speed_cases

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
