import IPRADerivations.Algebra.DividedPowers.CubicSeparable
import IPRADerivations.Algebra.DividedPowers.OddMapFrobenius
import IPRADerivations.Algebra.PolynomialHalfDifferential

/-! # Velocity at a ramified prime

The Jacobian bounds the degree before reduction. After reduction
the second motion equation forces the velocity to be a constant
times H^((p−1)/2) on the nonsingular cubic. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {p d : ℕ}
  {a z : R} {V P D : R[X]}

theorem OddCoordinate.velocity_degree [IsDomain R] (h : OddCoordinate a z V P d)
    (nz : z ≠ 0) (jac : jacobian V P = C z * D) : D.natDegree ≤ d*3 := by
  have den : PolynomialTop P d (P.coeff d) := ⟨h.den, rfl⟩
  have num : PolynomialTop V (2*d+1) (V.coeff (2*d+1)) := ⟨h.num, rfl⟩
  have bound : (X * jacobian V P).natDegree ≤ 3*d+1 := (jacobian_top den num).bound
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  have zero := coeff_eq_zero_of_natDegree_lt (bound.trans_lt (show 3*d+1 < i+1 by omega))
  rw [jac, coeff_X_mul, coeff_C_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_left nz

theorem OddIdentities.prime_velocity [CharP R p] (h : OddIdentities a 0 V 1 D d)
    (hp : p.Prime) (degree : 2*d+1 = p)
    (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64)) (bound : D.natDegree ≤ d*3) :
    ∃ b : R, D = C b * H (C a) X ^ d := by
  have four : IsUnit (4 : R) := by
    rw [show (4 : R) = 2*2 by ring]
    exact two.mul two
  apply half_differential_solution hp degree (H_top a) four (H_coprime two good) bound
  have motion := h.motion.2
  simp only [one_pow, one_mul, mul_one, derivative_one, mul_zero, map_zero,
    zero_mul, sub_zero] at motion
  rw [H_derivative]
  linear_combination 2 * motion

theorem OddCoordinate.velocity_reduction [IsDomain R] [IsIntegrallyClosed R] [CharP S p]
    (h : OddCoordinate a z V P d) (φ : R →+* S) (hp : p.Prime) (degree : 2*d+1 = p)
    (two : IsUnit (2 : R)) (nz : z ≠ 0) (ramified : φ z = 0)
    (good : IsUnit ((φ a)^4 - 64))
    (jac : jacobian V P = C z * D) (d0 : D.coeff 0 = z)
    (curve : H (C a) X * D ^ 2 = oddCubic (C a) V P) :
    ∃ b : S, D.map φ = C b * H (C (φ a)) X ^ d := by
  have ids := (h.integral_identities two nz jac d0 curve).map φ
  have den := (h.prime_reduction φ hp degree two nz ramified).2.1
  rw [ramified, den] at ids
  exact ids.prime_velocity hp degree (by simpa only [map_ofNat] using two.map φ) good
    (natDegree_map_le.trans (h.velocity_degree nz jac))

#print axioms OddCoordinate.velocity_degree
#print axioms OddIdentities.prime_velocity
#print axioms OddCoordinate.velocity_reduction

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
