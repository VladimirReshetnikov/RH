import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-! # Frobenius on a quadratic generator

Euler's criterion identifies conjugation over any algebra of odd
prime characteristic. The difference of the two mixed squares is
a unit even if the algebra has zero divisors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.QuadraticFrobenius

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
  {δ : ℕ} {α : R}

theorem nonsquare_power (R : Type*) [CommRing R] [CharP R p]
    (nonsquare : ¬ IsSquare (-(δ : ZMod p))) :
    IsUnit (-(δ : R)) ∧ (-(δ : R)) ^ (p / 2) = -1 := by
  have nz : -(δ : ZMod p) ≠ 0 := by
    intro h
    exact nonsquare (h.symm ▸ IsSquare.zero)
  let φ := ZMod.castHom (m := p) dvd_rfl R
  have euler := (ZMod.pow_div_two_eq_neg_one_or_one p nz).resolve_left
    (fun h => nonsquare ((ZMod.euler_criterion p nz).mpr h))
  constructor
  · simpa only [map_neg, map_natCast] using (isUnit_iff_ne_zero.mpr nz).map φ
  · simpa only [map_pow, map_neg, map_natCast, map_one] using congrArg φ euler

theorem conjugate (odd : Odd p) (nonsquare : ¬ IsSquare (-(δ : ZMod p)))
    (square : α^2 = -(δ : R)) : α^p = -α ∧ IsUnit α := by
  obtain ⟨unit, h⟩ := nonsquare_power R nonsquare
  rw [← square, sq] at unit
  refine ⟨?_, isUnit_of_mul_isUnit_left unit⟩
  rw [← square, ← pow_mul] at h
  have index : 2*(p/2)+1 = p := by obtain ⟨k,hk⟩ := odd; omega
  calc
    α^p = α^(2*(p/2)+1) := congrArg (α ^ ·) index.symm
    _ = -α := by rw [pow_succ, h, neg_one_mul]

theorem mixed_square (odd : Odd p) (nonsquare : ¬ IsSquare (-(δ : ZMod p)))
    (square : α^2 = -(δ : R)) {l m : ℕ}
    (two : IsUnit (2 : R)) (left : IsUnit (l : R)) (right : IsUnit (m : R)) :
    IsUnit ((((l : R) + m*α)^2)^p - (l + m*α)^2) := by
  obtain ⟨conj, unit⟩ := conjugate odd nonsquare square
  rw [← frobenius_def, map_pow, map_add, map_mul, map_natCast, map_natCast,
    frobenius_def, conj]
  convert ((((two.mul two).mul left).mul right).mul unit).neg using 1
  ring

#print axioms nonsquare_power
#print axioms conjugate
#print axioms mixed_square

end LeanProofs.IPRA.Algebra.QuadraticFrobenius
