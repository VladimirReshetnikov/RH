import IPRADerivations.Algebra.PolynomialHomogeneousRows
import IPRADerivations.Algebra.DividedPowers.OddMap

/-! # Comparing the shifts of two odd maps

For an outer denominator P of degree at most d and inner coordinate
U/Q², clear the powers of Q in P(U/Q²) Q^(2d+1). Comparing these
polynomials in both orders fixes the linear terms across the family. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def composedDenominator (P U Q : R[X]) (d : ℕ) : R[X] :=
  homogeneousSubst P U (Q^2) d * Q

namespace OddMapData

variable {a z y : R} {V P D U Q E : R[X]} {d e : ℕ}

theorem tangent (f : OddMapData a z V P D d) : V.coeff 1 = z^2 := by
  have j := congrArg (constantCoeff : R[X] →+* R) f.jac
  simpa [coeff_derivative, f.p0, f.v0, f.d0, sq] using j

theorem composition_zero (f : OddMapData a z V P D d) (g : OddMapData a y U Q E e) :
    (composedDenominator P U Q d).coeff 0 = 1 := by
  have w : (Q^2).coeff 0 = 1 := by rw [pow_coeff_zero, g.p0, one_pow]
  rw [composedDenominator, mul_coeff_zero, homogeneousSubst_zero _ _ g.v0 w, f.p0, g.p0, one_mul]

theorem composition_one (f : OddMapData a z V P D d) (g : OddMapData a y U Q E e) :
    (composedDenominator P U Q d).coeff 1 =
      (2 * (d : R) + 1) * Q.coeff 1 + P.coeff 1 * y^2 := by
  have w : (Q^2).coeff 0 = 1 := by rw [pow_coeff_zero, g.p0, one_pow]
  rw [composedDenominator, mul_coeff_one, homogeneousSubst_zero _ _ g.v0 w,
    homogeneousSubst_one f.den g.v0 w, pow_coeff_one_of_normalized g.p0,
    g.tangent, f.p0, g.p0]
  push_cast
  ring

theorem compare_linear (f : OddMapData a z V P D d) (g : OddMapData a y U Q E e)
    (comm : composedDenominator P U Q d = composedDenominator Q V P e) :
    (2 * (e : R) + 1 - y^2) * P.coeff 1 = (2 * (d : R) + 1 - z^2) * Q.coeff 1 := by
  have h := congrArg (fun p : R[X] => p.coeff 1) comm
  change (composedDenominator P U Q d).coeff 1 = (composedDenominator Q V P e).coeff 1 at h
  rw [f.composition_one g, g.composition_one f] at h
  linear_combination -h

/-- Normalization fixes the sign without a domain hypothesis. -/
theorem composition_eq_of_sq_eq (f : OddMapData a z V P D d) (g : OddMap a y U Q E e)
    (comm : composedDenominator P U Q d ^ 2 = composedDenominator Q V P e ^ 2) :
    composedDenominator P U Q d = composedDenominator Q V P e := by
  have unit : IsUnit ((composedDenominator P U Q d + composedDenominator Q V P e).coeff 0) := by
    rw [coeff_add, f.composition_zero g.toOddMapData, g.toOddMapData.composition_zero f,
      one_add_one_eq_two]
    exact g.two
  apply sub_eq_zero.mp
  apply zero_of_mul_of_unit_constant unit
  linear_combination comm

theorem calibrated_shift (f : OddMapData a z V P D d) (g : OddMap a y U Q E e)
    (comm : composedDenominator P U Q d ^ 2 = composedDenominator Q V P e ^ 2)
    {δ β : R} (degree : 2 * (e : R) + 1 = δ) (square : y^2 = -δ)
    (calibration : Q.coeff 1 = δ * β) :
    2 * P.coeff 1 = (2 * (d : R) + 1 - z^2) * β := by
  have unit : IsUnit δ := by
    have u := g.speed.pow 2
    rw [square] at u
    simpa using u.neg
  have h := f.compare_linear g.toOddMapData (f.composition_eq_of_sq_eq g comm)
  rw [degree, square, calibration] at h
  apply unit.mul_right_inj.mp
  linear_combination h

theorem scalar_shift (f : OddMapData a z V P D d) (g : OddMap a y U Q E e)
    (comm : composedDenominator P U Q d ^ 2 = composedDenominator Q V P e ^ 2)
    {δ β : R} (degree : 2 * (e : R) + 1 = δ) (square : y^2 = -δ)
    (calibration : Q.coeff 1 = δ * β) (scalar : 2 * (d : R) + 1 = z^2) :
    P.coeff 1 = 0 := by
  apply g.two.mul_right_inj.mp
  rw [f.calibrated_shift g comm degree square calibration, scalar, sub_self, zero_mul, mul_zero]

#print axioms scalar_shift
#print axioms tangent
#print axioms composition_zero
#print axioms compare_linear
#print axioms calibrated_shift

end OddMapData
end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
