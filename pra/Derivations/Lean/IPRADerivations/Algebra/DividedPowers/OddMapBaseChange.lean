import IPRADerivations.Algebra.DividedPowers.OddMapCommuting
import IPRADerivations.Algebra.DividedPowers.OddMapTangent
import IPRADerivations.Algebra.DividedPowers.OddMapVelocity

/-! # Specializing integral coordinates and their compositions

Keep the velocity over the original ring until the last step.
The resulting cover and the cleared commutation equation descend
even when the speed specializes to zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_homogeneousSubst (φ : R →+* S) (P V W : R[X]) (d : ℕ) :
    (homogeneousSubst P V W d).map φ =
      homogeneousSubst (P.map φ) (V.map φ) (W.map φ) d := by
  simp only [homogeneousSubst, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_C, coeff_map]

namespace DividedPowers.RationalMap

variable {u a z : R} {V P D U Q : R[X]} {d e : ℕ}

theorem CommuteCoordinates.map (h : CommuteCoordinates V P U Q d e) (φ : R →+* S) :
    CommuteCoordinates (V.map φ) (P.map φ) (U.map φ) (Q.map φ) d e := by
  unfold CommuteCoordinates composedNumerator composedDenominator at *
  simpa only [Polynomial.map_mul, Polynomial.map_pow, map_homogeneousSubst] using
    congrArg (Polynomial.map φ) h

theorem OddCover.map (h : OddCover u a V P D d) (φ : R →+* S) :
    OddCover (φ u) (φ a) (V.map φ) (P.map φ) (D.map φ) d := by
  refine ⟨?_, ?_, h.cop.map (mapRingHom φ), natDegree_map_le.trans h.den,
    natDegree_map_le.trans h.num, ?_, natDegree_map_le.trans h.vel, ?_⟩
  · rw [coeff_map, h.p0, map_one]
  · rw [coeff_map, h.v0, map_zero]
  · rw [coeff_map]
    exact h.top.map φ
  · simpa [H, oddCubic] using congrArg (Polynomial.map φ) h.curve

theorem OddCoordinate.integral_cover [IsDomain R] [IsIntegrallyClosed R]
    (h : OddCoordinate a z V P d) (two : IsUnit (2 : R)) (nz : z ≠ 0) :
    ∃ D : R[X], jacobian V P = C z * D ∧ OddIdentities a z V P D d ∧ OddCover a a V P D d := by
  obtain ⟨D, ⟨jac, d0, curve⟩, _⟩ := h.integral_velocity two nz
  refine ⟨D, jac, h.integral_identities two nz jac d0 curve, h.p0, h.v0, h.cop, h.den,
    h.num, h.unit, ?_, curve⟩
  rw [Nat.mul_comm]
  exact h.velocity_degree nz jac

#print axioms CommuteCoordinates.map
#print axioms OddCover.map
#print axioms OddCoordinate.integral_cover

end DividedPowers.RationalMap
end LeanProofs.IPRA.Algebra
