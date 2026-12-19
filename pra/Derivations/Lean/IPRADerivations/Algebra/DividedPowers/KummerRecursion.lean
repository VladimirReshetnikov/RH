import IPRADerivations.Algebra.DividedPowers.KummerFraction

/-! # The odd step and existence of polynomial multiples

For consecutive positive indices the known difference is X. Use
the Kummer relation to prove the polynomial product identity, then
cancel X in the series ring to recognize the odd multiple. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {a : R}
  {P V Q U : R[X]} {r : ℕ}

theorem Multiple.adjacent (h : Multiple a r P V) (k : Multiple a (r+1) Q U)
    (good : IsUnit (a^4 - 64)) (pos : 0 < r) :
    Multiple a (2*r+1) (leading (P^2) V (Q^2) U) (numerator (C a) (P^2) V (Q^2) U X) := by
  obtain ⟨f, hf, fv⟩ := h.series
  obtain ⟨g, hg, gu⟩ := k.series
  obtain ⟨rel, w, hw, eq⟩ := Kummer.adjacent hf hg pos
  have clear := relation_clear (b := ((P^2 : R[X]) : PowerSeries R))
    (c := ((Q^2 : R[X]) : PowerSeries R)) rel
  rw [← fv, ← gu] at clear
  have prod : X * numerator (C a) (P^2) V (Q^2) U X = trailing (P^2) V (Q^2) U ^ 2 := by
    apply Polynomial.coe_injective
    simpa only [numerator, center, leading, trailing, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, coe_two, Polynomial.coe_X] using clear
  have unit : IsUnit ((C a)^4 - 64) := by simpa only [map_sub, map_pow, map_ofNat] using good.map C
  refine fraction (h.leading_zero k) (step_coprime unit h.cop k.cop prod)
    (h.degree.adjacent k.degree prod) hw ?_
  have odd := odd_clear (b := ((P^2 : R[X]) : PowerSeries R))
    (c := ((Q^2 : R[X]) : PowerSeries R)) eq
  rw [← fv, ← gu] at odd
  apply mul_left_cancel₀ PowerSeries.X_ne_zero
  rw [← Polynomial.coe_X, ← Polynomial.coe_mul, prod]
  simpa only [trailing, leading, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_X] using odd

theorem multiples (good : IsUnit (a^4 - 64)) (r : ℕ) (pos : 0 < r) :
    ∃ P V : R[X], Multiple a r P V := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases one : r = 1
    · subst r
      exact ⟨_, _, identity a⟩
    obtain ⟨P, V, h⟩ := ih (r/2) (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one r with even | odd
    · rw [show r = 2*(r/2) by omega]
      exact ⟨_, _, h.double good (by omega)⟩
    · obtain ⟨Q, U, k⟩ := ih (r/2+1) (by omega) (by omega)
      rw [show r = 2*(r/2)+1 by omega]
      exact ⟨_, _, h.adjacent k good (by omega)⟩

#print axioms Multiple.adjacent
#print axioms multiples

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
