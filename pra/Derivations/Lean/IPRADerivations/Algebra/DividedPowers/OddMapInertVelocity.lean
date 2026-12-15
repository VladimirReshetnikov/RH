import IPRADerivations.Algebra.DividedPowers.OddMapVelocityAction
import IPRADerivations.Algebra.DividedPowers.OddMapContraction

/-! # An inert speed kills the contracted velocity at the origin

For p = 2r+1 the velocity of the first map is divisible after
reduction by the r-th power of the cubic. The leading term of the
second coordinate contributes the factor y^(2r). Thus a speed moved
by Frobenius suffices, even if its square is fixed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]
  {a z t : R} {V P U Q D : R[X]} {E : S[X]} {d e p r : ℕ}

theorem OddCoordinate.inert_velocity (h : OddCoordinate a z V P d)
    (k : TangentCoordinate a t U Q e)
    (jac : jacobian V P = C z * D) (φ : R →+* S)
    (half : 2*r+1 = p) (two : IsUnit (2 : S)) (nz : φ t ≠ 0) (diff : (φ t)^r ≠ 1)
    (vel : D.map φ = H (C (φ a)) X ^ r * expand S p E) :
    E.coeff 0 = 0 := by
  have nt : t ≠ 0 := fun eq => nz (by rw [eq, map_zero])
  obtain ⟨g, A, B, sg, ha, hb, eq⟩ := h.velocity_action k nt jac
  let T : S[X] := 4 + 4 * X^2 + C (φ a)^2 * X
  have low : D.map φ = X^r * (T^r * expand S p E) := by
    rw [vel, show H (C (φ a)) X = X*T by unfold H T; ring, mul_pow, mul_assoc]
  have ne : φ (PowerSeries.coeff 1 g) ^ r ≠ 1 := by
    rwa [FormalSeries.coeff_one_eq_tangent, sg.tangent]
  have row := FormalSeries.mapped_substitution_vanish φ sg.origin (ha.trans hb.symm)
    (by rwa [hb]) eq low ne
  have four : IsUnit (4 : S) := by rw [show (4 : S) = 2*2 by ring]; exact two.mul two
  have origin : T.coeff 0 = 4 := by simp [T, pow_coeff_zero]
  rw [mul_coeff_zero, pow_coeff_zero, origin, coeff_expand (by omega : 0 < p),
    if_pos (dvd_zero _), Nat.zero_div] at row
  exact (mul_eq_zero.mp row).resolve_left (four.pow _).ne_zero

#print axioms OddCoordinate.inert_velocity

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
