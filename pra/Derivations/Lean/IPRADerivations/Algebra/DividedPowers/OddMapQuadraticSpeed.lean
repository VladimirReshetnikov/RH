import IPRADerivations.Algebra.DividedPowers.OddMapInertExtension
import IPRADerivations.Algebra.QuadraticFrobenius

/-! # Detecting an inert speed from a quadratic symmetry -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R M S : Type*} [CommRing R] [CommRing M] [CommRing S] [IsDomain S]
  {a : R} {y : M} {U Q : M[X]} {e p δ : ℕ} [CharP S p]

theorem InertSpeed.of_quadratic (ι : R →+* M) (φ : M →+* S)
    (k : OddCoordinate (ι a) y U Q e) (hp : p.Prime) (odd : Odd p)
    (two : IsUnit (2 : R)) (square : (φ y)^2 = -(δ : S))
    (nonsquare : ¬ IsSquare (-(δ : ZMod p))) :
    InertSpeed M a (φ.comp ι) p := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨conj, unit⟩ := QuadraticFrobenius.conjugate odd nonsquare square
  refine ⟨ι, φ, y, U, Q, e, rfl, k, ?_⟩
  have two' : IsUnit (2 : S) := by simpa only [map_ofNat] using two.map (φ.comp ι)
  intro fixed
  apply (two'.mul unit).ne_zero
  rw [two_mul]
  exact neg_eq_iff_add_eq_zero.mp (conj.symm.trans fixed)

theorem OddCoordinate.inert_data [IsDomain M] [IsIntegrallyClosed M] [CharZero M]
    (ι : R →+* M) (φ : M →+* S) (k : OddCoordinate (ι a) y U Q e)
    (hp : p.Prime) {r : ℕ} (degree : 2*r+1 = p*p)
    (two : IsUnit (2 : R)) (square : (φ y)^2 = -(δ : S))
    (nonsquare : ¬ IsSquare (-(δ : ZMod p))) :
    (p : R) ≠ 0 ∧ InertSpeed M a (φ.comp ι) p ∧
      ∃ W : M[X], OddIdentities (ι a) y U Q W e := by
  have odd := (Nat.odd_mul.mp (show Odd (p*p) from ⟨r, degree.symm⟩)).1
  have two' : IsUnit (2 : M) := by simpa only [map_ofNat] using two.map ι
  obtain ⟨W, _, ids, _⟩ := k.integral_cover two' k.speed_ne_zero
  refine ⟨?_, InertSpeed.of_quadratic ι φ k hp odd two square nonsquare, W, ids⟩
  intro eq
  exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p : M) ≠ 0) (by simpa using congrArg ι eq)

#print axioms OddCoordinate.inert_data
#print axioms InertSpeed.of_quadratic

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
