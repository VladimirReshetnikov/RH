import IPRADerivations.Algebra.DividedPowers.OddMapInertReduction
import IPRADerivations.Algebra.DividedPowers.OddMapSign

/-! # An inert action with a scalar lift of its multiplier

When the squared parameter descends to the quadratic residue field
and does not vanish, the two contractions give a signed power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCoordinate

open Polynomial

variable {R S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing S] [IsDomain S] {p d e δ : ℕ} [CharP S p]
  {a z y : R} {α : S} {V P U Q : R[X]}

theorem cover_of_jacobian (h : OddCoordinate a z V P d) {D : R[X]}
    (two : IsUnit (2 : R)) (nz : z ≠ 0) (jac : jacobian V P = C z * D) :
    OddCover a a V P D d := by
  obtain ⟨E, eq, _, cover⟩ := h.integral_cover two nz
  have same := mul_left_cancel₀ (C_ne_zero.mpr nz) (eq.symm.trans jac)
  exact same ▸ cover

theorem inert_sign (h : OddCoordinate a z V P d) (g : OddCoordinate a y U Q e)
    (comm : CommuteCoordinates V P U Q d e) (φ : R →+* S)
    (hp : p.Prime) (degree : 2*d+1 = p*p)
    (two : IsUnit (2 : R)) (nz : z ≠ 0) (zero : φ z = 0)
    (good : IsUnit ((φ a)^4 - 64)) (mixed : φ y = 2 + α)
    (square : α^2 = -(δ : S)) (nonsquare : ¬ IsSquare (-(δ : ZMod p))) :
    (φ a ≠ 0) → ((φ a)^2)^(p*p) = (φ a)^2 →
    ∃ (D : R[X]) (j : ℕ), jacobian V P = C z * D ∧ OddIdentities a z V P D d ∧
      (j = 1 ∨ j = p-1) ∧ V.map φ = C ((j : S)^2) * X^(p*p) ∧ P.map φ = 1 ∧
      D.map φ = C (j : S) * H (C (φ a)) X ^ d := by
  intro ne fix
  obtain ⟨D, b, jac, ids, _, root, num, den, vel⟩ :=
    h.inert_reduction g comm φ hp degree two nz zero good mixed square nonsquare
  have cover := (h.cover_of_jacobian two nz jac).map φ
  obtain ⟨j, sign, eq⟩ := cover.sign_numeral hp degree (sq p).symm root num den vel ne fix
  exact ⟨D, j, jac, ids, sign, by rw [eq, num], den, by rw [eq, vel]⟩

#print axioms cover_of_jacobian
#print axioms inert_sign

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCoordinate
