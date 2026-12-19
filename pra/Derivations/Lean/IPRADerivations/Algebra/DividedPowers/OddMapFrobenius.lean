import IPRADerivations.Algebra.PolynomialPrimeDerivative
import IPRADerivations.Algebra.DividedPowers.OddMapDescent

/-! # The coordinate of a prime-degree map at zero speed

The first motion equation forces a pure p-th power and a constant
denominator. The reduction ring may have nilpotents. The original
speed only has to be nonzero in the integral domain. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {p d : ℕ}
  {a z : R} {V P D : R[X]}

theorem OddIdentities.prime_shape [CharP R p] (h : OddIdentities a 0 V P D d)
    (hp : p.Prime) (two : IsUnit (2 : R)) (degree : 2*d+1 = p)
    (v : V.coeff 0 = 0) (one : P.coeff 0 = 1)
    (num : V.natDegree ≤ p) (den : P.natDegree ≤ d) (top : IsUnit (V.coeff p)) :
    V = C (V.coeff p) * X^p ∧ P = 1 := by
  have diff := h.motion.1
  rw [map_zero, zero_mul, sub_eq_zero, mul_comm (P^2)] at diff
  have root : (P^2).coeff 0 = 1 := by rw [sq, mul_coeff_zero, one, one_mul]
  obtain ⟨shape, zero⟩ := derivative_prime_shape hp v root diff num top
  have low : (P^2).natDegree < p :=
    (natDegree_pow_le_of_le 2 den).trans_lt (by omega)
  have constant := derivative_constant_below_prime hp low zero
  rw [root, map_one] at constant
  refine ⟨shape, eq_of_sq_eq_of_unit_sum ?_ ?_⟩
  · rw [one, AddMonoidAlgebra.coeff_one_zero, one_add_one_eq_two]
    exact two
  · rw [constant, one_pow]

theorem OddCoordinate.prime_reduction [IsDomain R] [IsIntegrallyClosed R] [CharP S p]
    (h : OddCoordinate a z V P d) (φ : R →+* S) (hp : p.Prime) (degree : 2*d+1 = p)
    (two : IsUnit (2 : R)) (nz : z ≠ 0) (ramified : φ z = 0) :
    V.map φ = C (φ (V.coeff p)) * X^p ∧ P.map φ = 1 ∧ IsUnit (φ (V.coeff p)) := by
  obtain ⟨D, _, eqs⟩ := h.integral_certificate two nz
  have reduced := eqs.map φ
  rw [ramified] at reduced
  have top : IsUnit (φ (V.coeff p)) := by rw [← degree]; exact h.unit.map φ
  have num := h.num
  rw [degree] at num
  have shape := reduced.prime_shape hp (by simpa only [map_ofNat] using two.map φ) degree
    (by rw [coeff_map, h.v0, map_zero]) (by rw [coeff_map, h.p0, map_one])
    (natDegree_map_le.trans num) (natDegree_map_le.trans h.den) (by rw [coeff_map]; exact top)
  rw [coeff_map] at shape
  exact ⟨shape.1, shape.2, top⟩

#print axioms OddIdentities.prime_shape
#print axioms OddCoordinate.prime_reduction

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
