import IPRADerivations.Algebra.DividedPowers.OddMapIntegral
import IPRADerivations.Algebra.DividedPowers.OddMapReduction

/-! # Descend the motion and theta equations from the fraction field

The speed can be noninvertible in the good model and can vanish
after reduction. Use the fraction field only to prove equalities
between integral polynomials. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCoordinate

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]
  {a z : R} {V P D : R[X]} {d : ℕ}

theorem integral_identities (h : OddCoordinate a z V P d)
    (two : IsUnit (2 : R)) (nz : z ≠ 0)
    (jac : jacobian V P = C z * D) (d0 : D.coeff 0 = z)
    (curve : H (C a) X * D ^ 2 = oddCubic (C a) V P) :
    OddIdentities a z V P D d := by
  let f := algebraMap R (FractionRing R)
  have inj : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  refine OddIdentities.reflect f inj (OddMap.identities ?_)
  apply OddMap.of_numerator_unit
  · simpa only [map_ofNat] using two.map f
  · exact isUnit_iff_ne_zero.mpr (fun eq => nz (inj (eq.trans (map_zero f).symm)))
  · rw [coeff_map, h.p0, map_one]
  · rw [coeff_map, h.v0, map_zero]
  · rw [coeff_map, d0]
  · exact h.cop.map (mapRingHom f)
  · exact natDegree_map_le.trans h.den
  · exact natDegree_map_le.trans h.num
  · rw [coeff_map]
    exact h.unit.map f
  · simpa [jacobian] using congrArg (Polynomial.map f) jac
  · simpa [H, oddCubic] using congrArg (Polynomial.map f) curve

theorem integral_certificate [IsIntegrallyClosed R] (h : OddCoordinate a z V P d)
    (two : IsUnit (2 : R)) (nz : z ≠ 0) :
    ∃ D : R[X], jacobian V P = C z * D ∧ OddIdentities a z V P D d := by
  obtain ⟨D, ⟨jac, d0, curve⟩, _⟩ := h.integral_velocity two nz
  exact ⟨D, jac, h.integral_identities two nz jac d0 curve⟩

#print axioms integral_identities
#print axioms integral_certificate

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCoordinate
