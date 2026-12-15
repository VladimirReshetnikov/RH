import IPRADerivations.Algebra.DividedPowers.OddMapInput
import Mathlib.Algebra.CharP.Frobenius

/-! # Scalars of a Frobenius action on the translated cubic

The coordinate has multiplier c and the velocity has multiplier b.
Compare coefficients of X^p and X^(3p) to relate them. The original
Y coordinate retains a correction unless b a^p = a c. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] {p d : ℕ} [CharP R p]

theorem H_frobenius (hp : p.Prime) (a x : R) : H a x ^ p = H (a^p) (x^p) := by
  letI : Fact p.Prime := ⟨hp⟩
  change frobenius R p (H a x) = H (frobenius R p a) (frobenius R p x)
  simp only [H, map_add, map_mul, map_pow, map_ofNat]

private theorem scaled_cubic (a c t : R) (p : ℕ) :
    C t * H (C a) (C c * X^p) =
      C (4*t*c) * X^p + C (4*t*c^3) * X^(3*p) + C (t*a^2*c^2) * X^(2*p) := by
  simp only [H, map_mul, map_pow, map_ofNat, pow_mul, Nat.mul_comm 3 p, Nat.mul_comm 2 p]
  ring

theorem frobenius_multipliers (hp : p.Prime) (degree : 2*d+1 = p)
    {a b c : R} (two : IsUnit (2 : R)) (top : IsUnit c)
    (curve : H (C a) X * (C b * H (C a) X ^ d)^2 = oddCubic (C a) (C c * X^p) 1) :
    b^2 = c ∧ c^2 = 1 := by
  have left : H (C a) X * (C b * H (C a) X ^ d)^2 =
      C (b^2) * H (C (a^p)) (C 1 * X^p) := by
    rw [map_one, one_mul, map_pow, map_pow, ← H_frobenius hp, ← degree,
      pow_succ _ (2*d), Nat.mul_comm 2 d, pow_mul]
    ring
  have right : oddCubic (C a) (C c * X^p) 1 = C 1 * H (C a) (C c * X^p) := by
    rw [map_one]
    unfold oddCubic H
    ring
  rw [left, right, scaled_cubic, scaled_cubic] at curve
  have four : IsUnit (4 : R) := by rw [show (4 : R) = 2*2 by ring]; exact two.mul two
  have hp0 := hp.pos
  have low := congrArg (fun f : R[X] => f.coeff p) curve
  have high := congrArg (fun f : R[X] => f.coeff (3*p)) curve
  simp only [coeff_add, coeff_C_mul_X_pow, if_pos, if_neg (show p ≠ 3*p by omega),
    if_neg (show p ≠ 2*p by omega), if_neg (show 3*p ≠ p by omega),
    if_neg (show 3*p ≠ 2*p by omega), zero_add, add_zero, one_pow, mul_one] at low high
  have eq := four.mul_right_inj.mp low
  refine ⟨eq, top.mul_right_inj.mp ?_⟩
  rw [eq] at high
  linear_combination -(four.mul_right_inj.mp high)

omit [CharP R p] in
/-- The target may be a quotient of a truncated series ring. It
suffices that p vanishes, even if this ring is trivial. -/
theorem prime_power_second_coordinate {ℓ ν : ℕ} (hp : p.Prime) (zero : (p : R) = 0)
    (degree : 2*d+1 = ν) (power : ν = p^ℓ)
    {a b c x y : R} (curve : y^2 + a*x*y = x + x^3) :
    b * H a x ^ d * (2*y + a*x) - a * (c * x^ν) =
      2*b * y^ν + (b * a^ν - a*c) * x^ν := by
  have add (u v : R) : (u+v)^ν = u^ν + v^ν := by
    obtain ⟨r, eq⟩ := exists_add_pow_prime_pow_eq hp u v ℓ
    simpa only [zero, zero_mul, add_zero, power] using eq
  have two : (2 : R)^ν = 2 := by simpa only [one_pow, one_add_one_eq_two] using add 1 1
  have vel : H a x ^ d * (2*y + a*x) = (2*y + a*x)^ν := by
    rw [← velocity_sq a x y curve, ← pow_mul, ← degree, pow_succ]
  rw [mul_assoc b, vel, add, mul_pow, two, mul_pow]
  ring

theorem frobenius_second_coordinate (hp : p.Prime) (degree : 2*d+1 = p)
    {a b c x y : R} (curve : y^2 + a*x*y = x + x^3) :
    b * H a x ^ d * (2*y + a*x) - a * (c * x^p) =
      2*b * y^p + (b * a^p - a*c) * x^p :=
  prime_power_second_coordinate hp (CharP.cast_eq_zero R p) degree (pow_one p).symm curve

#print axioms prime_power_second_coordinate
#print axioms frobenius_second_coordinate
#print axioms frobenius_multipliers

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
