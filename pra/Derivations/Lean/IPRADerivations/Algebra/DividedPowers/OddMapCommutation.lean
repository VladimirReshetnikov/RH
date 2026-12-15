import IPRADerivations.Algebra.DividedPowers.OddMapSeriesAction
import IPRADerivations.Algebra.DividedPowers.OddMapCommuting

/-! # Two odd coordinates commute in characteristic zero

Apply the two pullbacks in either order to the identity series.
The tangents multiply, hence agree. Horizontal uniqueness identifies
the results and clearing the two units gives the polynomial identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open PowerSeries
open Polynomial (aeval)

variable {R : Type*} [CommRing R] {a z y : R} {V P U Q : Polynomial R} {d e : ℕ}

theorem aeval_series_X (p : Polynomial R) :
    aeval (X : PowerSeries R) p = (p : PowerSeries R) := by
  have eq : (aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom =
      Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro r
      change aeval (X : PowerSeries R) (Polynomial.C r) = ((Polynomial.C r : Polynomial R) : PowerSeries R)
      rw [Polynomial.aeval_C, Polynomial.coe_C]
      rfl
    · exact (Polynomial.aeval_X _).trans Polynomial.coe_X.symm
  exact DFunLike.congr_fun eq p

theorem OddCoordinate.composed_series (h : OddCoordinate a z V P d) (k : OddCoordinate a y U Q e) :
    ∃ g : PowerSeries R, HorizontalSeries a (y^2*z^2) g ∧
      (composedNumerator V U Q d : PowerSeries R) =
        g * (composedDenominator P U Q d : PowerSeries R)^2 := by
  obtain ⟨f, hf, hf'⟩ := k.series_action (horizontal_identity a)
  rw [one_mul] at hf'
  obtain ⟨g, hg, series⟩ := h.series_action hf'
  refine ⟨g, series, ?_⟩
  let ι : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have inner : ι U = f * ι (Q^2) := by
    rw [map_pow]
    rw [aeval_series_X, aeval_series_X] at hf
    exact hf
  have sub (T : Polynomial R) (m : ℕ) (deg : T.natDegree ≤ m) :
      ι (homogeneousSubst T U (Q^2) m) = aeval f T * (ι Q ^ 2) ^ m := by
    rw [homogeneousSubst_map ι deg inner, map_pow, Polynomial.aeval_def]
    have base : ι.comp Polynomial.C = algebraMap R (PowerSeries R) := by
      apply RingHom.ext
      intro r
      change ((Polynomial.C r : Polynomial R) : PowerSeries R) = _
      rw [Polynomial.coe_C]
      rfl
    rw [base]
  change ι (homogeneousSubst V U (Q^2) (2*d+1)) = g * ι (homogeneousSubst P U (Q^2) d * Q) ^ 2
  rw [map_mul, sub V _ h.num, sub P _ h.den, hg, pow_succ _ (2*d), pow_mul _ 2 d]
  ring

theorem OddCoordinate.commute [IsDomain R] [CharZero R]
    (h : OddCoordinate a z V P d) (k : OddCoordinate a y U Q e) (hz : z ≠ 0) (hy : y ≠ 0) :
    CommuteCoordinates V P U Q d e := by
  obtain ⟨f, hf, left⟩ := h.composed_series k
  obtain ⟨g, hg, right⟩ := k.composed_series h
  rw [mul_comm (z^2)] at hg
  have eq := hf.unique hg (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hz))
  unfold CommuteCoordinates
  apply Polynomial.coe_injective
  rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, left, right, eq]
  ring

#print axioms OddCoordinate.commute

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
