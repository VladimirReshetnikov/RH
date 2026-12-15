import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Fourth roots in fields where −1 is a nonsquare -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

variable {F : Type*} [Field F] [Fintype F]

theorem square_of_mul_nonsquare {u x : F} (sign : ¬ IsSquare u)
    (h : ¬ IsSquare (u*x)) : IsSquare x := by
  classical
  by_contra bad
  have eq := quadraticChar_neg_one_iff_not_isSquare.mpr h
  rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr sign,
    quadraticChar_neg_one_iff_not_isSquare.mpr bad] at eq
  norm_num at eq

theorem square_of_neg_nonsquare (sign : ¬ IsSquare (-1 : F)) {x : F}
    (h : ¬ IsSquare (-x)) : IsSquare x :=
  square_of_mul_nonsquare sign (by simpa using h)

theorem fourth_root_of_square (sign : ¬ IsSquare (-1 : F)) {x : F} (h : IsSquare x) :
    ∃ a : F, a^4 = x := by
  obtain ⟨b, rfl⟩ := h
  by_cases sq : IsSquare (-b)
  · obtain ⟨a, ha⟩ := sq
    exact ⟨a, by rw [show a^4 = (a*a)^2 by ring, ← ha, neg_sq, pow_two]⟩
  obtain ⟨a, ha⟩ := square_of_neg_nonsquare sign sq
  exact ⟨a, by rw [ha]; ring⟩

#print axioms square_of_mul_nonsquare
#print axioms square_of_neg_nonsquare
#print axioms fourth_root_of_square

end LeanProofs.IPRA.Algebra
