import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases

/-! # Inert residues at discriminant −7 with p congruent to 3 modulo 4 -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

private theorem check_seven (r : ℕ) (hr : r < 7) :
    (¬ IsSquare (r : ZMod 7)) ↔ r = 3 ∨ r = 5 ∨ r = 6 := by
  interval_cases r <;> decide

theorem nonsquare_neg_seven {p : ℕ} [Fact p.Prime] :
    (p % 4 = 3 ∧ ¬ IsSquare (-7 : ZMod p)) ↔ p % 28 = 3 ∨ p % 28 = 19 ∨ p % 28 = 27 := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases mod4 : p % 4 = 3
  · have sign : legendreSym p (-1) = -1 := by
      rw [legendreSym.eq_neg_one_iff, Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
      exact fun h => h mod4
    have reciprocity : legendreSym p (-7) = legendreSym 7 p := by
      rw [show (-7 : ℤ) = -1 * (7 : ℕ) by decide, legendreSym.mul, sign,
        legendreSym.quadratic_reciprocity_three_mod_four (q := 7) mod4 (by decide), neg_one_mul]
    have ns : (¬ IsSquare (-7 : ZMod p)) ↔ ¬ IsSquare (p : ZMod 7) := by
      rw [← legendreSym.eq_neg_one_iff', ← reciprocity, legendreSym.eq_neg_one_iff]
      norm_num
    rw [ns, ← ZMod.natCast_mod p 7, check_seven _ (Nat.mod_lt _ (by decide))]
    omega
  · omega

#print axioms nonsquare_neg_seven

end LeanProofs.IPRA.Algebra
