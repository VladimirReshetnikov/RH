import IPRADerivations.Algebra.DividedPowers.KummerHomogeneous
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.LinearCombination

/-! # The two steps of the binary Kummer recursion, up to an annihilator

Let `ev : P →+* J` be a ring map (evaluation of polynomial jets at the formal
first coordinate), and keep the invariant `t · (ev V − x · ev B) = 0` for the
pair `(B, V)` of a multiple with first coordinate `x`.

* `ladder_double`: from `x₂ (1 − x²)² = middle a x x` (doubling), the pair
  `(leading B V B V ^ 2, numerator a B V B V 0)` satisfies the invariant for `x₂`
  with the same `t`.
* `ladder_adjacent`: from `x' X (1 − x_s x_r)² = (x_s − x_r)²` (adjacent step),
  `Y W = trailing²` with `ev Y = X = T₂ w`, `w` a unit, the pair
  `(leading², W)` satisfies the invariant for `x'` with `t T₂`.

The certificates are polynomial: substitute `ev V = x · ev B + e` and collect the
terms with `e`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

open LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer (middle center leading trailing numerator)

variable {P J : Type*} [CommRing P] [CommRing J]

theorem ladder_double (ev : P →+* J) (a : P) {B V : P} {x x2 t : J}
    (inv : t * (ev V - x * ev B) = 0) (kd : x2 * (1 - x * x) ^ 2 = middle (ev a) x x) :
    t * (ev (numerator a B V B V 0) - x2 * ev (leading B V B V ^ 2)) = 0 := by
  set β := ev B
  set e := ev V - x * β with he
  have hν : ev V = x * β + e := by rw [he]; ring
  simp only [numerator, center, leading, map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero,
    zero_mul, sub_zero]
  rw [hν]
  unfold middle at kd
  linear_combination (-t * β ^ 4) * kd + (2*(ev a)^2*β^3*x + (ev a)^2*β^2*e - 4*β^3*x^3*x2 + 12*β^3*x^2 + 4*β^3*x*x2 + 4*β^3 - 6*β^2*e*x^2*x2 + 12*β^2*e*x + 2*β^2*e*x2 - 4*β*e^2*x*x2 + 4*β*e^2 - e^3*x2) * inv

theorem ladder_adjacent (ev : P →+* J) {Br Vr Bs Vs Y W : P} {xr xs xp X T2 w t : J}
    (invr : t * (ev Vr - xr * ev Br) = 0) (invs : t * (ev Vs - xs * ev Bs) = 0)
    (ka : xp * X * (1 - xs * xr) ^ 2 = (xs - xr) ^ 2)
    (hW : Y * W = trailing Br Vr Bs Vs ^ 2) (hY : ev Y = X) (hX : X = T2 * w) (hw : IsUnit w) :
    t * T2 * (ev W - xp * ev (leading Br Vr Bs Vs ^ 2)) = 0 := by
  have hW' := congrArg ev hW
  simp only [map_mul, map_pow, trailing, map_sub] at hW'
  rw [hY] at hW'
  have key : t * X * (ev W - xp * ev (leading Br Vr Bs Vs ^ 2)) = 0 := by
    set br := ev Br
    set bs := ev Bs
    set e1 := ev Vr - xr * br with he1
    set e2 := ev Vs - xs * bs with he2
    have h1 : ev Vr = xr * br + e1 := by rw [he1]; ring
    have h2 : ev Vs = xs * bs + e2 := by rw [he2]; ring
    simp only [leading, map_sub, map_mul, map_pow]
    rw [h1, h2] at hW' ⊢
    linear_combination t * hW' + (-t * (br * bs) ^ 2) * ka + (-2*X*br*bs^2*xp*xr*xs^2 + 2*X*br*bs^2*xp*xs - 4*X*br*bs*e2*xp*xr*xs + 2*X*br*bs*e2*xp - 2*X*br*e2^2*xp*xr - X*bs^2*e1*xp*xs^2 - 2*X*bs*e1*e2*xp*xs - X*e1*e2^2*xp + 2*br*bs^2*xr - 2*br*bs^2*xs - 2*br*bs*e2 + bs^2*e1) * invr + (-2*X*br^2*bs*xp*xr^2*xs + 2*X*br^2*bs*xp*xr - X*br^2*e2*xp*xr^2 - 2*br^2*bs*xr + 2*br^2*bs*xs + br^2*e2) * invs
  rw [hX] at key
  have k2 : w * (t * T2 * (ev W - xp * ev (leading Br Vr Bs Vs ^ 2))) = 0 := by
    linear_combination key
  exact hw.mul_left_cancel (k2.trans (mul_zero w).symm)

#print axioms ladder_double
#print axioms ladder_adjacent

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
