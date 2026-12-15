import IPRADerivations.Algebra.DividedPowers.OddMapBaseChange
import IPRADerivations.Algebra.DividedPowers.OddMapInert
import IPRADerivations.Algebra.QuadraticFrobenius

/-! # Reduction at an inert prime from two commuting integral coordinates

The auxiliary coordinate can have any odd degree. Its speed 2 + α
after reduction has both components nonzero at every odd prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCoordinate

open Polynomial

variable {R S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing S] [IsDomain S] {p d e δ : ℕ} [CharP S p]
  {a z y : R} {α : S} {V P U Q : R[X]}

theorem inert_reduction (h : OddCoordinate a z V P d) (g : OddCoordinate a y U Q e)
    (comm : CommuteCoordinates V P U Q d e) (φ : R →+* S)
    (hp : p.Prime) (degree : 2*d+1 = p*p)
    (two : IsUnit (2 : R)) (nz : z ≠ 0) (zero : φ z = 0)
    (good : IsUnit ((φ a)^4 - 64)) (mixed : φ y = 2 + α)
    (square : α^2 = -(δ : S)) (nonsquare : ¬ IsSquare (-(δ : ZMod p))) :
    ∃ (D : R[X]) (b : S), jacobian V P = C z * D ∧ OddIdentities a z V P D d ∧
      IsUnit b ∧ b^4 = 1 ∧ V.map φ = C (b^2) * X^(p*p) ∧ P.map φ = 1 ∧
      D.map φ = C b * H (C (φ a)) X ^ d := by
  obtain ⟨D, jac, ids, cover⟩ := h.integral_cover two nz
  have j : jacobian (V.map φ) (P.map φ) = 0 := by
    simpa [jacobian, zero] using congrArg (Polynomial.map φ) jac
  have unit : IsUnit (2 : S) := by simpa only [map_ofNat] using two.map φ
  letI : Fact p.Prime := ⟨hp⟩
  have odd := hp.eq_two_or_odd.resolve_left (by intro eq; rw [eq] at degree; omega)
  have half : 2*(p/2)+1 = p := by omega
  have diff : (U.map φ).coeff 1 ^ p ≠ (U.map φ).coeff 1 := by
    rw [coeff_map, g.tangent, map_pow, mixed, ← sub_ne_zero]
    apply IsUnit.ne_zero
    simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul] using
      QuadraticFrobenius.mixed_square (l := 2) (m := 1) ⟨p/2, half.symm⟩ nonsquare square unit
        (by simpa using unit) (by simp)
  obtain ⟨b, hb⟩ := (cover.map φ).inert_shape hp half degree unit good j (comm.map φ)
    (by rw [coeff_map, g.v0, map_zero]) (by rw [coeff_map, g.p0, map_one]) diff
  exact ⟨D, b, jac, ids, hb⟩

#print axioms inert_reduction

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.OddCoordinate
