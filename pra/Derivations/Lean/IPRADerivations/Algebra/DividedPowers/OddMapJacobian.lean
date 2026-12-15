import IPRADerivations.Algebra.DividedPowers.CubicSeparable
import IPRADerivations.Algebra.DividedPowers.OddMapInput

/-! # Recovering the speed from a morphism between two cubics

Allow different parameters in the source and target. Differentiating
the target equation gives divisibility of the Jacobian by the velocity.
The degree bounds force the quotient to be a scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] {V P D W : R[X]} {a : R} {d : ℕ}

theorem velocity_dvd_jacobian (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64))
    (cop : IsCoprime P V) (curve : W * D ^ 2 = oddCubic (C a) V P) :
    D ∣ jacobian V P := by
  have sep := odd_cubic_coprime two good cop
  rw [← curve, sq] at sep
  apply sep.of_mul_left_right.of_mul_left_left.dvd_of_dvd_mul_left
  have eq := odd_cubic_derivative a V P
  rw [← curve, derivative_mul, derivative_sq, map_ofNat] at eq
  refine ⟨P * (derivative W * D + W * 2 * derivative D) - 6 * derivative P * W * D, ?_⟩
  unfold jacobian
  linear_combination -eq

theorem velocity_top (two : IsUnit (2 : R))
    (den : P.natDegree ≤ d) (num : V.natDegree ≤ 2*d+1) (top : IsUnit (V.coeff (2*d+1)))
    (left : PolynomialTop W 3 4) (bound : D.natDegree ≤ 3*d)
    (curve : W * D^2 = oddCubic (C a) V P) :
    IsUnit (D.coeff (3*d)) := by
  have dp : PolynomialTop P d (P.coeff d) := ⟨den, rfl⟩
  have dv : PolynomialTop V (2*d+1) (V.coeff (2*d+1)) := ⟨num, rfl⟩
  have dd : PolynomialTop D (3*d) (D.coeff (3*d)) := ⟨bound, rfl⟩
  have l := (left.mul dd.square).reindex (e := 6*d+3) (by omega)
  rw [curve] at l
  have eq := (odd_cubic_top dp dv a).coeff.symm.trans l.coeff
  have four : IsUnit (4 : R) := by rw [show (4 : R) = 2*2 by ring]; exact two.mul two
  have unit := four.mul (top.pow 3)
  rw [eq, sq] at unit
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right unit)

theorem jacobian_degree (den : P.natDegree ≤ d) (num : V.natDegree ≤ 2*d+1) :
    (jacobian V P).natDegree ≤ 3*d := by
  have dp : PolynomialTop P d (P.coeff d) := ⟨den, rfl⟩
  have dv : PolynomialTop V (2*d+1) (V.coeff (2*d+1)) := ⟨num, rfl⟩
  have bound : (X * jacobian V P).natDegree ≤ 3*d+1 := (jacobian_top dp dv).bound
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [← coeff_X_mul]
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_lt (Nat.succ_lt_succ hi))

theorem jacobian_scalar (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64))
    (cop : IsCoprime P V) (den : P.natDegree ≤ d) (num : V.natDegree ≤ 2*d+1)
    (top : IsUnit (V.coeff (2*d+1))) (left : PolynomialTop W 3 4)
    (bound : D.natDegree ≤ 3*d) (curve : W * D^2 = oddCubic (C a) V P) :
    ∃ z : R, jacobian V P = C z * D := by
  have unit := velocity_top two den num top left bound curve
  have dd : PolynomialTop D (3*d) (D.coeff (3*d)) := ⟨bound, rfl⟩
  exact dd.exists_constant_mul unit (jacobian_degree den num)
    (velocity_dvd_jacobian two good cop curve)

#print axioms velocity_dvd_jacobian
#print axioms velocity_top
#print axioms jacobian_scalar

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
