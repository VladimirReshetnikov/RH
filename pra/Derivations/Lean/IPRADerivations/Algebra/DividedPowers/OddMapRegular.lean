import IPRADerivations.Algebra.DividedPowers.OddMapCommutation
import IPRADerivations.Algebra.ResidueCharacteristic

/-! # The speed of an odd coordinate cannot vanish in characteristic zero

A zero speed forces a zero Jacobian. Coprimality would then make
the nonconstant numerator divide its derivative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {a z y : R}
  {V P U Q : R[X]} {d e : ℕ}

theorem OddCoordinate.speed_ne_zero [CharZero R] (h : OddCoordinate a z V P d) : z ≠ 0 := by
  intro hz
  have cubic : H (C a) X ≠ 0 := by
    intro eq
    have top := (H_top a).coeff
    rw [eq, coeff_zero] at top
    norm_num at top
  have pull := h.pullback
  rw [hz, map_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at pull
  have jac := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp pull).resolve_left cubic)
  have div : V ∣ derivative V := by
    apply h.cop.symm.dvd_of_dvd_mul_left
    rw [mul_comm, sub_eq_zero.mp (show derivative V * P - 2 * V * derivative P = 0 from jac)]
    exact dvd_mul_of_dvd_left (dvd_mul_left V 2) _
  have top := le_natDegree_of_ne_zero h.unit.ne_zero
  have pos : V.natDegree ≠ 0 := by omega
  exact (natDegree_derivative_lt pos).not_ge (natDegree_le_of_dvd div (derivative_ne_zero.mpr pos))

theorem OddCoordinate.commute_of_reduction {K : Type*} [CommRing K] {p : ℕ} [CharP K p]
    (h : OddCoordinate a z V P d) (k : OddCoordinate a y U Q e)
    (ρ : R →+* K) (hp : 1 < p) (nz : (p : R) ≠ 0) :
    CommuteCoordinates V P U Q d e := by
  letI := charZero_of_residue_map ρ hp nz
  exact h.commute k h.speed_ne_zero k.speed_ne_zero

#print axioms OddCoordinate.speed_ne_zero
#print axioms OddCoordinate.commute_of_reduction

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
