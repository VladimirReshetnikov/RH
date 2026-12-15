import IPRADerivations.Algebra.PolynomialHomogeneousCoprime
import IPRADerivations.Algebra.PolynomialHomogeneousTop
import IPRADerivations.Algebra.DividedPowers.OddMapComposition

/-! # From commuting coordinates to a common theta shift

Commutation here is the polynomial cross product of the two composites.
Coprimality gives divisibility and the top and constant rows remove
the quotient. No sign or denominator comparison is required as input. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def composedNumerator (V U Q : R[X]) (d : ℕ) : R[X] :=
  homogeneousSubst V U (Q^2) (2*d+1)

def CommuteCoordinates (V P U Q : R[X]) (d e : ℕ) : Prop :=
  composedNumerator V U Q d * composedDenominator Q V P e ^ 2 =
    composedNumerator U V P e * composedDenominator P U Q d ^ 2

namespace OddMapData

variable {a z y : R} {V P D U Q E : R[X]} {d e : ℕ}

theorem numerator_unit (f : OddMapData a z V P D d) : IsUnit (V.coeff (2*d+1)) :=
  isUnit_of_mul_isUnit_right (f.lead.symm ▸ f.top.pow 2 : IsUnit (z^2 * V.coeff (2*d+1)))

theorem composition_coprime (f : OddMapData a z V P D d) (g : OddMapData a y U Q E e) :
    IsCoprime (composedNumerator V U Q d) (composedDenominator P U Q d ^ 2) := by
  have inner : IsCoprime U (Q^2) := by
    rw [sq]
    exact g.cop.symm.mul_right g.cop.symm
  have h := homogeneousSubst_coprime f.cop.symm inner f.num f.den f.numerator_unit
  have cop : IsCoprime (composedNumerator V U Q d) (composedDenominator P U Q d) := by
    rw [sq Q] at h
    unfold composedNumerator composedDenominator
    rw [sq Q]
    exact h.of_mul_right_left.mul_right h.of_mul_right_right.of_mul_right_left
  rw [sq]
  exact cop.mul_right cop

theorem composition_degree (f : OddMapData a z V P D d) (g : OddMapData a y U Q E e) :
    ∃ b : R, IsUnit b ∧ PolynomialTop (composedDenominator P U Q d) (d*(2*e+1)+e) b := by
  have num : PolynomialTop U (2*e+1) (U.coeff (2*e+1)) := ⟨g.num, rfl⟩
  have den : PolynomialTop Q e (Q.coeff e) := ⟨g.den, rfl⟩
  have row := num.homogeneous (Nat.lt_succ_of_le den.square.bound) P d
  exact ⟨_, (f.top.mul (g.numerator_unit.pow d)).mul g.top, row.mul den⟩

theorem squared_denominators (f : OddMapData a z V P D d) (g : OddMapData a y U Q E e)
    (comm : CommuteCoordinates V P U Q d e) :
    composedDenominator P U Q d ^ 2 = composedDenominator Q V P e ^ 2 := by
  obtain ⟨_, unit, left⟩ := f.composition_degree g
  obtain ⟨_, _, right⟩ := g.composition_degree f
  have div : composedDenominator P U Q d ^ 2 ∣ composedDenominator Q V P e ^ 2 := by
    apply (f.composition_coprime g).symm.dvd_of_dvd_mul_left
    rw [show _ = _ from comm]
    exact dvd_mul_left _ _
  have right' := right.reindex (show e*(2*d+1)+d = d*(2*e+1)+e by ring)
  have one : (composedDenominator P U Q d ^ 2).coeff 0 = 1 := by
    rw [pow_coeff_zero, f.composition_zero g, one_pow]
  have eq := left.square.eq_constant_mul (unit.pow 2) one right'.square.bound div
  rw [pow_coeff_zero, g.composition_zero f, one_pow, map_one, one_mul] at eq
  exact eq.symm

theorem commuting_shift (f : OddMapData a z V P D d) (g : OddMap a y U Q E e)
    (comm : CommuteCoordinates V P U Q d e)
    {δ β : R} (degree : 2 * (e : R) + 1 = δ) (square : y^2 = -δ)
    (calibration : Q.coeff 1 = δ * β) :
    2 * P.coeff 1 = (2 * (d : R) + 1 - z^2) * β :=
  f.calibrated_shift g (f.squared_denominators g.toOddMapData comm) degree square calibration

/-- Choose β once for the entire centralizer of the calibrating map. -/
theorem exists_common_shift (g : OddMap a y U Q E e)
    (square : y^2 = -(2 * (e : R) + 1)) :
    ∃ β : R, Q.coeff 1 = (2 * (e : R) + 1) * β ∧
      ∀ {z : R} {V P D : R[X]} {d : ℕ}, OddMapData a z V P D d →
        CommuteCoordinates V P U Q d e →
          2 * P.coeff 1 = (2 * (d : R) + 1 - z^2) * β := by
  have unit : IsUnit (2 * (e : R) + 1) := by
    have u := g.speed.pow 2
    rw [square] at u
    simpa using u.neg
  obtain ⟨i, inv⟩ := unit.exists_right_inv
  have cal : Q.coeff 1 = (2 * (e : R) + 1) * (i * Q.coeff 1) := by
    rw [← mul_assoc, inv, one_mul]
  exact ⟨_, cal, fun f comm => f.commuting_shift g comm rfl square cal⟩

#print axioms exists_common_shift
#print axioms composition_coprime
#print axioms squared_denominators
#print axioms commuting_shift

end OddMapData
end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
