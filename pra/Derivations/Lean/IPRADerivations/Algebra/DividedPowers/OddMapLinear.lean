import IPRADerivations.Algebra.DividedPowers.OddMapTangent
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # The degree-one map remaining after Frobenius contraction

The original and target parameters may differ. The two extremal
coefficient identities determine the coordinate and velocity from
one fourth root of unity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCover

open Polynomial

variable {R : Type*} [CommRing R] {V P D : R[X]} {u a : R}

theorem linear (h : OddCover u a V P D 0)
    (two : IsUnit (2 : R)) (good : IsUnit (a^4 - 64)) :
    ∃ b : R, IsUnit b ∧ b^4 = 1 ∧ V = C (b^2) * X ∧ P = 1 ∧ D = C b := by
  have den : PolynomialTop P 0 1 := ⟨h.den, h.p0⟩
  have num : PolynomialTop V 1 (V.coeff 1) := ⟨h.num, rfl⟩
  have top : IsUnit (V.coeff 1) := h.top
  have four : IsUnit (4 : R) := by rw [show (4 : R) = 2*2 by ring]; exact two.mul two
  have lead := leading_relation den num (H_top u) (odd_cubic_top den num a) four top
    (h.speed two good) h.curve
  have tan := h.tangent two good
  rw [tan, one_pow, ← pow_add] at lead
  rw [tan, sq] at top
  refine ⟨_, isUnit_of_mul_isUnit_left top, lead, ?_, ?_, eq_C_of_natDegree_le_zero h.vel⟩
  · have v := eq_X_add_C_of_natDegree_le_one num.bound
    rwa [h.v0, map_zero, add_zero, tan] at v
  · have q := eq_C_of_natDegree_le_zero h.den
    rwa [h.p0, map_one] at q

#print axioms linear

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCover
