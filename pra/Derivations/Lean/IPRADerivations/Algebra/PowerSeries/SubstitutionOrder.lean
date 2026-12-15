import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Leading terms under a change of formal parameter

An identity between a polynomial and its substitution, up to two
factors agreeing at the origin, constrains its first possible nonzero
coefficient. The identity can be specialized along any ring map. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FormalSeries

open PowerSeries
open Polynomial (aeval)

variable {R S : Type*} [CommRing R] [CommRing S] {f : PowerSeries R}

theorem constant_aeval_origin (hf : constantCoeff f = 0) (p : Polynomial R) :
    constantCoeff (aeval f p) = p.coeff 0 := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hf, Polynomial.coeff_zero_eq_eval_zero]
  have h : (constantCoeff (R := R)).comp (algebraMap R (PowerSeries R)) = RingHom.id R := by
    ext r
    exact constantCoeff_C r
  rw [h]
  rfl

theorem map_aeval (φ : R →+* S) (f : PowerSeries R) (p : Polynomial R) :
    map φ (aeval f p) = aeval (map φ f) (p.map φ) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
  have eq : (map φ).comp (algebraMap R (PowerSeries R)) =
      (algebraMap S (PowerSeries S)).comp φ := by
    apply RingHom.ext
    intro r
    exact map_C φ r
  rw [eq]

theorem constant_map (φ : R →+* S) (f : PowerSeries R) :
    constantCoeff (map φ f) = φ (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

theorem coeff_one_eq_tangent (f : PowerSeries R) :
    coeff 1 f = constantCoeff (derivative R f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  simp

theorem substitution_vanish [IsDomain R] {A B : PowerSeries R} {D T : Polynomial R} {r : ℕ}
    (zero : constantCoeff f = 0) (same : constantCoeff A = constantCoeff B)
    (nz : constantCoeff B ≠ 0) (eq : aeval X D * A = aeval f D * B)
    (low : D = Polynomial.X^r * T) (diff : coeff 1 f ^ r ≠ 1) :
    T.coeff 0 = 0 := by
  obtain ⟨g, hg⟩ := X_dvd_iff.mpr zero
  have tangent : coeff 1 f = constantCoeff g := by
    rw [hg, coeff_one_mul]
    simp
  rw [tangent] at diff
  rw [low, map_mul, map_pow, Polynomial.aeval_X, map_mul, map_pow,
    Polynomial.aeval_X, hg, mul_pow, mul_assoc, mul_assoc (X^r), mul_assoc (X^r)] at eq
  have row := congrArg constantCoeff (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) eq)
  rw [map_mul, constant_aeval_origin constantCoeff_X, same, map_mul, map_mul, map_pow,
    mul_assoc, constant_aeval_origin (hg ▸ zero : constantCoeff (X*g) = 0)] at row
  by_contra ne
  exact diff (mul_right_cancel₀ (mul_ne_zero ne nz) (row.symm.trans (one_mul _).symm))

theorem mapped_substitution_vanish [IsDomain S] {A B : PowerSeries R}
    {D : Polynomial R} {T : Polynomial S} {r : ℕ} (φ : R →+* S)
    (zero : constantCoeff f = 0) (same : constantCoeff A = constantCoeff B)
    (nz : φ (constantCoeff B) ≠ 0) (eq : aeval X D * A = aeval f D * B)
    (low : D.map φ = Polynomial.X^r * T) (diff : φ (coeff 1 f) ^ r ≠ 1) :
    T.coeff 0 = 0 := by
  have h := congrArg (map φ) eq
  rw [map_mul, map_mul, map_aeval, map_aeval, map_X] at h
  refine substitution_vanish ?_ ?_ ?_ h low ?_
  · rw [constant_map, zero, map_zero]
  · rw [constant_map, constant_map, same]
  · rwa [constant_map]
  · rwa [coeff_map]

#print axioms mapped_substitution_vanish
#print axioms map_aeval
#print axioms substitution_vanish

end LeanProofs.IPRA.Algebra.FormalSeries
