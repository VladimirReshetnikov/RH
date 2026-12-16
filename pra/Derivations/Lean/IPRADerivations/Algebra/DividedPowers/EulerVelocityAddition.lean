import IPRADerivations.Algebra.DividedPowers.EulerIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Velocities add under the explicit addition law, for any derivation

Let `D` be a map on a commutative ring with the sum and product rules
that kills the curve parameter. If two points of the translated cubic
`y² + a x y = x + x³` move with velocities `r` and `s`, and `(X, Y)` is
their sum in the cleared form `L² X = numX`, `L³ Y = numY` with
`L = 1 − x z` a unit, then `(X, Y)` moves with velocity `r + s`.

This is the forward direction of `derivative_X` and `derivative_Y`.
No division by 2 or 3 and no Taylor solution are used, so the statement
holds in every characteristic. In characteristic `p` it shows that
multiplication by `p` has velocity zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

variable {A : Type*} [CommRing A]

/-- The sum and product rules, together with `D a = 0` for the curve parameter. -/
structure IsDerivationAt (D : A → A) (a : A) : Prop where
  add : ∀ x y, D (x + y) = D x + D y
  mul : ∀ x y, D (x * y) = D x * y + x * D y
  const : D a = 0

namespace IsDerivationAt

variable {D : A → A} {a : A} (h : IsDerivationAt D a)
include h

theorem zero : D 0 = 0 := by
  have e := h.add 0 0
  rw [add_zero] at e
  linear_combination -e

theorem one : D 1 = 0 := by
  have e := h.mul 1 1
  rw [mul_one, one_mul] at e
  linear_combination -e

theorem neg (x : A) : D (-x) = -D x := by
  have e := h.add x (-x)
  rw [add_neg_cancel, h.zero] at e
  linear_combination -e

theorem sub (x y : A) : D (x - y) = D x - D y := by
  rw [sub_eq_add_neg, h.add, h.neg, ← sub_eq_add_neg]

theorem natCast (k : ℕ) : D (k : A) = 0 := by
  induction k with
  | zero => simpa using h.zero
  | succ k ih => rw [Nat.cast_succ, h.add, ih, h.one, add_zero]

theorem two : D (2 : A) = 0 := by
  rw [show (2 : A) = 1 + 1 by norm_num, h.add, h.one, add_zero]

theorem three : D (3 : A) = 0 := by
  rw [show (3 : A) = 2 + 1 by norm_num, h.add, h.two, h.one, add_zero]

theorem sq (x : A) : D (x ^ 2) = 2 * x * D x := by
  rw [pow_two, h.mul]
  ring

theorem cube (x : A) : D (x ^ 3) = 3 * x ^ 2 * D x := by
  rw [pow_succ, h.mul, h.sq]
  ring

theorem den_eq (x z : A) : D (den x z) = dDen x z (D x) (D z) := by
  unfold den dDen
  rw [h.sub, h.one, h.mul]
  ring

theorem numX_eq (x y z w : A) :
    D (numX a x y z w) = dNumX a x y z w (D x) (D y) (D z) (D w) := by
  unfold numX dNumX
  simp only [h.add, h.mul, h.one, h.const, h.two, h.sq]
  ring

theorem numY_eq (x y z w : A) :
    D (numY a x y z w) = dNumY a x y z w (D x) (D y) (D z) (D w) := by
  unfold numY dNumY
  simp only [h.add, h.mul, h.sub, h.one, h.const, h.two, h.three, h.sq, h.den_eq]
  ring

end IsDerivationAt

/-- The point `(x, y)` moves with velocity `r` under `D`. -/
def Velocity (D : A → A) (a x y r : A) : Prop :=
  D x = r * (2 * y + a * x) ∧ D y = r * (1 + 3 * x ^ 2 - a * y)

/-- Velocities add along the cleared addition law. -/
theorem velocity_add {D : A → A} {a x y z w X Y r s : A} (hD : IsDerivationAt D a)
    (h : y ^ 2 + a * x * y = x + x ^ 3) (k : w ^ 2 + a * z * w = z + z ^ 3)
    (u : Velocity D a x y r) (v : Velocity D a z w s)
    (unit : IsUnit (den x z))
    (hX : den x z ^ 2 * X = numX a x y z w) (hY : den x z ^ 3 * Y = numY a x y z w) :
    Velocity D a X Y (r + s) := by
  obtain ⟨dx, dy⟩ := u
  obtain ⟨dz, dw⟩ := v
  have ex := derivative_X a x y z w r s h k
  have ey := derivative_Y a x y z w r s h k
  simp only at ex ey
  rw [← dx, ← dy, ← dz, ← dw] at ex ey
  have DX := congrArg D hX
  have DY := congrArg D hY
  rw [hD.mul, hD.sq, hD.den_eq, hD.numX_eq] at DX
  rw [hD.mul, hD.cube, hD.den_eq, hD.numY_eq] at DY
  set L := den x z
  constructor
  · -- L³ D X = L dNumX − 2 L² dDen X, and the cleared identity for X gives the rest.
    have key : L ^ 3 * D X = L ^ 3 * ((r + s) * (2 * Y + a * X)) := by
      linear_combination L * DX + ex - 2 * dDen x z (D x) (D z) * hX
        - (r + s) * (2 * hY + a * L * hX)
    exact (unit.pow 3).mul_left_cancel key
  · -- L⁴ D Y = L dNumY − 3 L³ dDen Y, and numX² = L⁴ X².
    have key : L ^ 4 * D Y = L ^ 4 * ((r + s) * (1 + 3 * X ^ 2 - a * Y)) := by
      linear_combination L * DY + ey - 3 * dDen x z (D x) (D z) * hY
        - (r + s) * (3 * (L ^ 2 * X + numX a x y z w) * hX - a * L * hY)
    exact (unit.pow 4).mul_left_cancel key

#print axioms velocity_add

/-- Cleared closure of the addition law: the polynomial that must vanish is a
combination of the two curve equations. -/
theorem closure_polynomial (a x y z w : A) :
    numY a x y z w ^ 2 + a * den x z * numX a x y z w * numY a x y z w -
        den x z ^ 4 * numX a x y z w - numX a x y z w ^ 3 =
      (-a^4*x*z^3 - a^3*w*x^2*z^3 - 7*a^3*w*x*z^2 - a^3*w*z - a^3*y*z^3 - a^2*w^2*x^2*z^2 - 10*a^2*w^2*x*z - a^2*w^2 - 6*a^2*w*y*z^2 + a^2*x^2*z^5 + a^2*x*z^4 + a^2*x*z^2 + a^2*z - 4*a*w^3*x - 12*a*w^2*y*z - 12*a*w*x^2*z^2 - 12*a*w*x*z^3 - 12*a*w*x*z - 12*a*w*z^2 - 8*w^3*y - 12*w^2*x^2*z - 12*w^2*x*z^2 - 12*w^2*x - 12*w^2*z + x^2*z^6 + 6*x^2*z^4 + 9*x^2*z^2 + 6*x*z^5 + 20*x*z^3 + 6*x*z + 9*z^4 + 6*z^2 + 1) * (y ^ 2 + a * x * y - x - x ^ 3) +
      (-a^4*x^3*z - a^3*w*x^3 - a^3*x^2*y*z - 2*a^2*w*x^2*y - 5*a^2*x^4*z - a^2*x^3*z^2 - a^2*x^3 - 5*a^2*x^2*z - 4*a*w*x^4 - 4*a*w*x^2 - 4*a*x^3*y*z - 4*a*x*y*z - 8*w*x^3*y - 8*w*x*y + x^6*z^2 - 6*x^5*z - 6*x^4*z^2 - 3*x^4 - 4*x^3*z - 3*x^2*z^2 - 6*x^2 - 6*x*z + 1) * (w ^ 2 + a * z * w - z - z ^ 3) := by
  unfold numX numY den
  ring

/-- The cleared sum of two points of the curve is on the curve. -/
theorem curve_add {a x y z w X Y : A}
    (h : y ^ 2 + a * x * y = x + x ^ 3) (k : w ^ 2 + a * z * w = z + z ^ 3)
    (unit : IsUnit (den x z))
    (hX : den x z ^ 2 * X = numX a x y z w) (hY : den x z ^ 3 * Y = numY a x y z w) :
    Y ^ 2 + a * X * Y = X + X ^ 3 := by
  have c := closure_polynomial a x y z w
  rw [show y ^ 2 + a * x * y - x - x ^ 3 = 0 by linear_combination h,
    show w ^ 2 + a * z * w - z - z ^ 3 = 0 by linear_combination k,
    mul_zero, mul_zero, add_zero] at c
  set L := den x z
  set U := numX a x y z w
  set V := numY a x y z w
  have key : L ^ 6 * (Y ^ 2 + a * X * Y) = L ^ 6 * (X + X ^ 3) := by
    linear_combination c + (a * L * (L ^ 3 * Y) - L ^ 4 - ((L ^ 2 * X) ^ 2 + L ^ 2 * X * U + U ^ 2)) * hX
      + (L ^ 3 * Y + V + a * L * U) * hY
  exact (unit.pow 6).mul_left_cancel key

#print axioms curve_add

/-- The parameter of the curve moves with velocity `y` for the weighted derivation
`w · D₀`, where `w = 1 + 3 x² − a y` and `D₀ y = y`. No inverse of `w` is needed. -/
theorem velocity_of_parameter {D₀ : A → A} {a x y : A} (hD : IsDerivationAt D₀ a)
    (hy : D₀ y = y) (h : y ^ 2 + a * x * y = x + x ^ 3) :
    Velocity (fun t => (1 + 3 * x ^ 2 - a * y) * D₀ t) a x y y := by
  have e := congrArg D₀ h
  simp only [hD.add, hD.mul, hD.sq, hD.cube, hD.const, hy] at e
  constructor
  · show (1 + 3 * x ^ 2 - a * y) * D₀ x = y * (2 * y + a * x)
    linear_combination -e
  · show (1 + 3 * x ^ 2 - a * y) * D₀ y = y * (1 + 3 * x ^ 2 - a * y)
    rw [hy]
    ring

/-- A derivation multiplied by a fixed element is a derivation. -/
theorem IsDerivationAt.weighted {D : A → A} {a : A} (hD : IsDerivationAt D a) (w : A) :
    IsDerivationAt (fun t => w * D t) a :=
  ⟨fun x y => by simp only [hD.add]; ring, fun x y => by simp only [hD.mul]; ring,
    by simp only [hD.const, mul_zero]⟩

#print axioms velocity_of_parameter

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
