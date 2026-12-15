import IPRADerivations.Algebra.DividedPowers.OddMapDifferential
import IPRADerivations.Algebra.DividedPowers.ThetaConstant

/-! # Polynomial data for an odd map on the translated cubic

The polynomials V, P, D give the coordinate V/P² and the velocity
multiplier D/P³. The two equations for the Jacobian and the cubic
yield the differential identities and the theta identity. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R]

structure OddMapData (a z : R) (V P D : R[X]) (d : ℕ) : Prop where
  p0 : P.coeff 0 = 1
  v0 : V.coeff 0 = 0
  d0 : D.coeff 0 = z
  cop : IsCoprime P V
  den : P.natDegree ≤ d
  num : V.natDegree ≤ 2*d+1
  top : IsUnit (P.coeff d)
  lead : z ^ 2 * V.coeff (2*d+1) = P.coeff d ^ 2
  jac : derivative V * P - 2 * V * derivative P = C z * D
  curve : H (C a) X * D ^ 2 = oddCubic (C a) V P

/-- The unit hypotheses can be derived separately from the local modulus. -/
structure OddMap (a z : R) (V P D : R[X]) (d : ℕ) : Prop extends OddMapData a z V P D d where
  two : IsUnit (2 : R)
  speed : IsUnit z

theorem H_derivative (a : R) : derivative (H (C a) X) = 2 * K (C a) X := by
  unfold H K
  simp only [map_add, derivative_mul, derivative_pow, derivative_C, derivative_ofNat, derivative_X]
  norm_num
  simp only [map_ofNat]
  ring

namespace OddMap

variable {a z : R} {V P D : R[X]} {d : ℕ}

theorem motion (h : OddMap a z V P D d) :
    P ^ 2 * derivative V - V * derivative (P ^ 2) = C z * (P * D) ∧
      (P ^ 2 * derivative (P * D) - 2 * (P * D) * derivative (P ^ 2)) * H (C a) X +
        P * D * P ^ 2 * K (C a) X =
          C z * P ^ 2 * (2 * (P ^ 2) ^ 2 + 6 * V ^ 2 + C a ^ 2 * V * P ^ 2) := by
  apply odd_map_motion a _ _ _ _ _ _ (H_derivative a) h.jac h.curve
  rw [coeff_ofNat_mul, h.d0]
  exact h.two.mul h.speed

theorem curve_congruence (h : OddMap a z V P D d) :
    P ^ 2 ∣ H (C a) X * (derivative V * P - 2 * V * derivative P) ^ 2 - 4 * C (z ^ 2) * V ^ 3 := by
  rw [h.jac, mul_pow, map_pow]
  refine ⟨C z ^ 2 * (C a ^ 2 * V ^ 2 + 4 * V * P ^ 2), ?_⟩
  have eq := h.curve
  unfold oddCubic at eq
  linear_combination C z ^ 2 * eq

private theorem coprime_constant (P : R[X]) {c : R} (hc : IsUnit c) : IsCoprime P (C c) := by
  obtain ⟨v, hv⟩ := (hc.map (C : R →+* R[X])).exists_left_inv
  exact ⟨0, v, by rw [zero_mul, zero_add, hv]⟩

theorem theta (h : OddMap a z V P D d) :
    H (C a) X * (derivative (derivative P) * P - derivative P ^ 2) +
        K (C a) X * derivative P * P =
      (C (2 * (d : R) + 1) * X + C (2 * P.coeff 1)) * P ^ 2 - C z ^ 2 * V := by
  let U : R[X] := 4 + 4 * X ^ 2 + C a ^ 2 * X
  have split : H (C a) X = X * U := by
    unfold H U
    ring
  have x : PolynomialTop (X : R[X]) 1 1 := PolynomialTop.variable_top
  have tail : PolynomialTop (C a ^ 2 * X) 2 0 := by
    apply PolynomialTop.low
    rw [← map_pow]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt natDegree_X_le (by decide))
  have top (i j : R) : PolynomialTop (C i + C j * X ^ 2 + C a ^ 2 * X) 2 j := by
    have low : PolynomialTop (C i) 2 0 := PolynomialTop.low (by simp)
    have row := (low.add (((PolynomialTop.constant j).mul x.square).reindex (by decide))).add tail
    simpa using row
  have cubic : PolynomialTop U 2 4 := by simpa only [U, map_ofNat] using top 4 4
  have slope : PolynomialTop (K (C a) X) 2 6 := by simpa only [K, map_ofNat] using top 2 6
  have l0 : (K (C a) X).coeff 0 = 2 := by
    change constantCoeff (K (C a) X) = 2
    simp [K]
  have two : IsCoprime P 2 := by simpa only [map_ofNat] using coprime_constant P h.two
  have curve := h.curve_congruence
  rw [split] at curve
  rw [split, ← map_pow (C : R →+* R[X]) z 2]
  have diff := H_derivative a
  rw [split] at diff
  have den : PolynomialTop P d (P.coeff d) := ⟨h.den, rfl⟩
  have num : PolynomialTop V (2*d+1) (V.coeff (2*d+1)) := ⟨h.num, rfl⟩
  exact theta_constant den num cubic slope h.p0 h.v0 l0 h.top h.lead
    diff two h.cop (coprime_constant P (h.speed.pow 2)) curve

#print axioms motion
#print axioms curve_congruence
#print axioms theta

end OddMap
end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
