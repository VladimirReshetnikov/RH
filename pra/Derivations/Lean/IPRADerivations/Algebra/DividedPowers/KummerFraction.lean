import IPRADerivations.Algebra.DividedPowers.KummerCoprime
import IPRADerivations.Algebra.DividedPowers.KummerDegree
import IPRADerivations.Algebra.DividedPowers.KummerMultiples

/-! # Polynomial representatives for the Kummer recursion

Keep the square root of the denominator, the exact top rows and
a formal series representing the fraction. The same construction
handles a known difference of zero or of one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

open Polynomial

variable {R : Type*} [CommRing R] {a : R} {P V Q U : R[X]} {r s : ℕ}

structure Multiple (a : R) (r : ℕ) (P V : R[X]) : Prop where
  p0 : P.coeff 0 = 1
  v0 : V.coeff 0 = 0
  cop : IsCoprime (P^2) V
  degree : Degree r (P^2) V
  series : ∃ f : PowerSeries R, HorizontalSeries a ((r : R)^2) f ∧
    (V : PowerSeries R) = f * ((P^2 : R[X]) : PowerSeries R)

theorem identity (a : R) : Multiple a 1 1 X := by
  refine ⟨by simp, by simp, by rw [one_pow]; exact isCoprime_one_left, ?_, PowerSeries.X, ?_, by simp⟩
  · constructor
    · simpa using (PolynomialTop.low (P := (1 : R[X])) (d := 1) (by simp))
    · simpa using (PolynomialTop.variable_top (R := R))
  · simpa using horizontal_identity a

theorem Multiple.leading_zero (h : Multiple a r P V) (k : Multiple a s Q U) :
    (leading (P^2) V (Q^2) U).coeff 0 = 1 := by
  simp [leading, mul_coeff_zero, pow_coeff_zero, h.p0, k.p0, h.v0, k.v0]

theorem fraction {P V : R[X]} {w : PowerSeries R}
    (p0 : P.coeff 0 = 1) (cop : IsCoprime P V) (deg : Degree r (P^2) V)
    (hw : HorizontalSeries a ((r : R)^2) w)
    (val : (V : PowerSeries R) = w * (P : PowerSeries R)^2) :
    Multiple a r P V := by
  refine ⟨p0, ?_, ?_, deg, w, hw, by rw [Polynomial.coe_pow]; exact val⟩
  · have row := congrArg PowerSeries.constantCoeff val
    simpa [hw.origin] using row
  · rw [sq]
    exact cop.mul_left cop

theorem coe_two : ((2 : R[X]) : PowerSeries R) = 2 :=
  map_ofNat (Polynomial.coeToPowerSeries.ringHom : R[X] →+* PowerSeries R) 2

variable [IsDomain R] [CharZero R]

theorem Multiple.double (h : Multiple a r P V) (good : IsUnit (a^4 - 64)) (pos : 0 < r) :
    Multiple a (2*r) (leading (P^2) V (P^2) V) (numerator (C a) (P^2) V (P^2) V 0) := by
  obtain ⟨f, hf, val⟩ := h.series
  obtain ⟨w, hw, eq⟩ := Kummer.double hf pos
  have unit : IsUnit ((C a)^4 - 64) := by simpa only [map_sub, map_pow, map_ofNat] using good.map C
  refine fraction (h.leading_zero h) (step_coprime unit h.cop h.cop (by simp [trailing]))
    (h.degree.double a) hw ?_
  have clear := double_clear (b := ((P^2 : R[X]) : PowerSeries R)) eq
  rw [← val] at clear
  simpa only [numerator, center, leading, Polynomial.coe_add, Polynomial.coe_sub,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, coe_two,
    Polynomial.coe_zero] using clear

#print axioms identity
#print axioms fraction
#print axioms Multiple.double

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
