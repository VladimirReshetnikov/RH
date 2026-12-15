import IPRADerivations.Algebra.DividedPowers.OddMapInertExtension
import IPRADerivations.Algebra.QuadraticFrobenius

/-! # Detecting an inert speed from a quadratic symmetry -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R M S : Type*} [CommRing R] [CommRing M] [CommRing S] [IsDomain S]
  {a : R} {y : M} {U Q : M[X]} {e p δ : ℕ} [CharP S p]

theorem InertTangent.of_quadratic {t : M} (ι : R →+* M) (φ : M →+* S)
    (k : TangentCoordinate (ι a) t U Q e) (hp : p.Prime)
    (two : IsUnit (2 : R)) (square : φ t = -(δ : S))
    (nonsquare : ¬ IsSquare (-(δ : ZMod p))) :
    InertTangent M a (φ.comp ι) p := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨unit, pow⟩ := QuadraticFrobenius.nonsquare_power S nonsquare
  refine ⟨ι, φ, t, U, Q, e, rfl, k, by rw [square]; exact unit.ne_zero, ?_⟩
  have two' : IsUnit (2 : S) := by simpa only [map_ofNat] using two.map (φ.comp ι)
  rw [square, pow]
  intro eq
  apply two'.ne_zero
  rw [← one_add_one_eq_two]
  exact neg_eq_iff_add_eq_zero.mp eq

theorem InertTangent.of_nonsquare {V P : R[X]} (φ : R →+* S)
    (k : TangentCoordinate a (-(δ : R)) V P e) (hp : p.Prime)
    (two : IsUnit (2 : R)) (nonsquare : ¬ IsSquare (-(δ : ZMod p))) :
    InertTangent R a φ p :=
  of_quadratic (a := a) (RingHom.id R) φ k hp two (by rw [map_neg, map_natCast]) nonsquare

theorem OddCoordinate.inert_data [IsDomain M] [IsIntegrallyClosed M] [CharZero M]
    (ι : R →+* M) (φ : M →+* S) (k : OddCoordinate (ι a) y U Q e)
    (hp : p.Prime)
    (two : IsUnit (2 : R)) (square : (φ y)^2 = -(δ : S))
    (nonsquare : ¬ IsSquare (-(δ : ZMod p))) :
    (p : R) ≠ 0 ∧ InertTangent M a (φ.comp ι) p ∧
      ∃ W : M[X], OddIdentities (ι a) y U Q W e := by
  have two' : IsUnit (2 : M) := by simpa only [map_ofNat] using two.map ι
  obtain ⟨W, _, ids, _⟩ := k.integral_cover two' k.speed_ne_zero
  refine ⟨?_, InertTangent.of_quadratic ι φ k.horizontal hp two (by rw [map_pow, square]) nonsquare, W, ids⟩
  intro eq
  exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p : M) ≠ 0) (by simpa using congrArg ι eq)

#print axioms InertTangent.of_nonsquare
#print axioms OddCoordinate.inert_data
#print axioms InertTangent.of_quadratic

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
