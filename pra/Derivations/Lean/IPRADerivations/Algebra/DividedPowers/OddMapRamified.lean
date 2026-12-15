import IPRADerivations.Algebra.DividedPowers.CubicFrobenius
import IPRADerivations.Algebra.DividedPowers.OddMapVelocity

/-! # Ramified reduction of an integral odd coordinate

A single choice of integral velocity and a single unit in the
reduction ring work for both coordinates. The scalar is supplied by
the polynomial map, without choosing a square root in the residue ring. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCoordinate

open Polynomial

variable {R S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S]
  {a z : R} {V P : R[X]} {d p : ℕ} [CharP S p]

theorem ramified_reduction (h : OddCoordinate a z V P d)
    (φ : R →+* S) (hp : p.Prime) (degree : 2*d+1 = p)
    (two : IsUnit (2 : R)) (nz : z ≠ 0) (ramified : φ z = 0)
    (good : IsUnit ((φ a)^4 - 64)) :
    ∃ (D : R[X]) (b : S), jacobian V P = C z * D ∧ OddIdentities a z V P D d ∧
      IsUnit b ∧ b^4 = 1 ∧ V.map φ = C (b^2) * X^p ∧ P.map φ = 1 ∧
      D.map φ = C b * H (C (φ a)) X ^ d := by
  obtain ⟨D, ⟨jac, d0, curve⟩, _⟩ := h.integral_velocity two nz
  obtain ⟨b, vel⟩ := h.velocity_reduction φ hp degree two nz ramified good jac d0 curve
  obtain ⟨num, den, top⟩ := h.prime_reduction φ hp degree two nz ramified
  have eq : H (C (φ a)) X * (D.map φ)^2 = oddCubic (C (φ a)) (V.map φ) (P.map φ) := by
    simpa [H, oddCubic] using congrArg (Polynomial.map φ) curve
  rw [num, den, vel] at eq
  have u : IsUnit (2 : S) := by simpa only [map_ofNat] using two.map φ
  obtain ⟨sqb, sqc⟩ := frobenius_multipliers hp degree u top eq
  have unit : IsUnit b := by
    rw [← sqb, sq] at top
    exact isUnit_of_mul_isUnit_left top
  refine ⟨D, b, jac, h.integral_identities two nz jac d0 curve, unit, ?_, ?_, den, vel⟩
  · rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, sqb, sqc]
  · rw [num, sqb]

#print axioms ramified_reduction

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCoordinate
