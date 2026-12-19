import Mathlib.RingTheory.PowerSeries.Inverse
import IPRADerivations.Algebra.DividedPowers.KummerSeries

/-! # Addition from a known difference series

The quadratic leading coefficient has constant term one. Divide the
middle coefficient by that unit to obtain the sum of the roots, then
subtract the known root. The tangent identifies the new branch. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

open PowerSeries

variable {R : Type*} [CommRing R] {a m n : R} {f g z : PowerSeries R}

theorem middle_tangent (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    constantCoeff (derivative (middle (C a) f g)) =
      2 * (constantCoeff (derivative f) + constantCoeff (derivative g)) := by
  simp [middle, Derivation.leibniz, hf, hg, map_ofNat]

theorem leading_unit (hf : constantCoeff f = 0) :
    IsUnit ((1 - f*g)^2) := by
  apply isUnit_iff_constantCoeff.mpr
  simp [hf]

variable [IsDomain R] [CharZero R]

theorem addition (hf : HorizontalSeries a (m^2) f) (hg : HorizontalSeries a (n^2) g)
    (hm : m ≠ 0) (hn : n ≠ 0) (sum : m+n ≠ 0)
    (rel : relation (C a) f g z = 0) (zero : constantCoeff z = 0)
    (tangent : constantCoeff (derivative z) = (m-n)^2) :
    ∃ w : PowerSeries R, HorizontalSeries a ((m+n)^2) w ∧
      relation (C a) f g w = 0 ∧ (1 - f*g)^2 * (w+z) = middle (C a) f g ∧
      (1 - f*g)^2 * w * z = (f-g)^2 := by
  obtain ⟨u, hu⟩ := ((leading_unit (g := g) hf.origin).dvd : (1-f*g)^2 ∣ middle (C a) f g)
  have eq : (1-f*g)^2 * (u-z + z) = middle (C a) f g := by rw [sub_add_cancel, ← hu]
  obtain ⟨root, product⟩ := other_root rel eq
  have origin : constantCoeff u = 0 := by
    have row := congrArg constantCoeff hu.symm
    simpa [middle, hf.origin, hg.origin] using row
  refine ⟨u-z, horizontal_sum hf hg hm hn sum root ?_ ?_, root, eq, product⟩
  · rw [map_sub, zero, origin, sub_zero]
  · have row := congrArg constantCoeff (congrArg (derivative (R := R)) hu)
    rw [middle_tangent hf.origin hg.origin, hf.tangent, hg.tangent, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, origin, zero_mul, add_zero,
      map_pow, map_sub, map_one, map_mul, hf.origin, zero_mul, sub_zero, one_pow, one_mul] at row
    rw [map_sub, map_sub, tangent, ← row]
    ring

#print axioms addition

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
