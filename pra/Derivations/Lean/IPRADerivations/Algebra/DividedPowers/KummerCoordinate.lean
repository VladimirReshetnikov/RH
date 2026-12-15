import IPRADerivations.Algebra.DividedPowers.KummerRecursion
import IPRADerivations.Algebra.DividedPowers.OddMapCommutation

/-! # The odd multiplication coordinate from the Kummer fractions

Reverse the series chain rule. Clearing the denominator in the
formal pullback gives a polynomial identity by injectivity. The
odd-degree top rows give exactly the two required degree bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open PowerSeries FormalSeries
open Polynomial (aeval)

variable {R : Type*} [CommRing R] {a z : R} {V P : Polynomial R} {f : PowerSeries R}

theorem HorizontalSeries.fraction_pullback (hf : HorizontalSeries a (z^2) f)
    (val : (V : PowerSeries R) = f * (P : PowerSeries R)^2)
    (p0 : P.coeff 0 = 1) (v0 : V.coeff 0 = 0) :
    V.coeff 1 = z^2 ∧
    H (Polynomial.C a) Polynomial.X * jacobian V P ^ 2 =
      Polynomial.C z ^ 2 * oddCubic (Polynomial.C a) V P := by
  have eq : aeval X V = f * aeval X P ^ 2 := by
    rw [aeval_series_X, aeval_series_X, val]
  have diff := series_chain eq
  rw [derivative_X, one_mul] at diff
  constructor
  · have row := congrArg constantCoeff diff.symm
    rw [constant_aeval_origin constantCoeff_X, map_mul, map_pow, constant_aeval_origin constantCoeff_X,
      hf.tangent, p0, one_pow, mul_one] at row
    simpa [jacobian, Polynomial.coeff_derivative, p0, v0] using row
  · apply Polynomial.coe_injective
    rw [← aeval_series_X, ← aeval_series_X]
    simp only [map_mul, map_pow, H, oddCubic, map_add, map_ofNat, Polynomial.aeval_X,
      Polynomial.aeval_C, ← diff, eq]
    have pull := hf.pullback
    rw [map_pow] at pull
    unfold H at pull
    change (4 * X + 4 * X^3 + C a ^ 2 * X ^ 2) * (derivative R f * aeval X P ^ 3)^2 =
      C z ^ 2 * oddCubic (C a) (f * aeval X P ^ 2) (aeval X P)
    unfold oddCubic
    linear_combination (aeval X P)^6 * pull

namespace Kummer

variable [IsDomain R] {n d : ℕ}

theorem Multiple.coordinate (h : Multiple a n P V) (odd : Odd n) (degree : 2*d+1 = n*n) :
    OddCoordinate a (n : R) V P d := by
  obtain ⟨f, hf, val⟩ := h.series
  rw [Polynomial.coe_pow] at val
  obtain ⟨tangent, pull⟩ := hf.fraction_pullback val h.p0 h.v0
  have den := h.degree.den
  have num := h.degree.num
  have parity : n%2 ≠ 0 := by rw [Nat.odd_iff.mp odd]; decide
  rw [if_neg parity, sq n, ← degree] at den num
  have bound := den.lower
  rw [Polynomial.natDegree_pow] at bound
  have cop := h.cop
  rw [sq] at cop
  exact ⟨h.p0, h.v0, tangent, cop.of_mul_left_left, by omega, num.bound,
    num.coeff.symm ▸ isUnit_one, pull⟩

theorem odd_coordinate [CharZero R] (good : IsUnit (a^4 - 64))
    (odd : Odd n) (degree : 2*d+1 = n*n) :
    ∃ V P : Polynomial R, OddCoordinate a (n : R) V P d := by
  obtain ⟨P, V, h⟩ := multiples good n (by obtain ⟨k, hk⟩ := odd; omega)
  exact ⟨V, P, h.coordinate odd degree⟩

theorem odd_multiplication [CharZero R] (good : IsUnit (a^4 - 64)) (odd : Odd n) :
    ∃ (d : ℕ) (V P : Polynomial R), 2*d+1 = n*n ∧ OddCoordinate a (n : R) V P d ∧
      V.coeff (n*n) = 1 := by
  obtain ⟨d, hd⟩ := Nat.odd_mul.mpr (And.intro odd odd)
  obtain ⟨P, V, h⟩ := multiples good n (by obtain ⟨k, hk⟩ := odd; omega)
  refine ⟨d, V, P, hd.symm, h.coordinate odd hd.symm, ?_⟩
  simpa only [sq n, Nat.odd_iff.mp odd, if_neg (by decide : (1 : ℕ) ≠ 0)] using h.degree.num.coeff

theorem prime_multiplication [CharZero R] {S : Type*} [CommRing S] [Nontrivial S]
    [CharP S n] (ρ : R →+* S) (prime : n.Prime) (two : IsUnit (2 : R))
    (good : IsUnit (a^4 - 64)) :
    ∃ (d : ℕ) (V P : Polynomial R), 2*d+1 = n*n ∧ OddCoordinate a (n : R) V P d ∧
      V.coeff (n*n) = 1 := by
  apply odd_multiplication good
  apply Nat.odd_iff.mpr
  apply prime.eq_two_or_odd.resolve_left
  intro h
  apply (two.map ρ).ne_zero
  rw [map_ofNat, ← Nat.cast_ofNat (n := 2), ← h, CharP.cast_eq_zero S n]

#print axioms prime_multiplication
#print axioms odd_multiplication
#print axioms HorizontalSeries.fraction_pullback
#print axioms Multiple.coordinate
#print axioms odd_coordinate

end Kummer
end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
