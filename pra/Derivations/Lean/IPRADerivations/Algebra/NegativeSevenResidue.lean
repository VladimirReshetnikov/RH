import IPRADerivations.Algebra.QuarticBinomial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases

/-! # Inert residues at discriminant −7 -/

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

theorem nonsquare_neg_seven_one {p : ℕ} [Fact p.Prime] :
    (p % 4 = 1 ∧ ¬ IsSquare (-7 : ZMod p)) ↔ p % 28 = 5 ∨ p % 28 = 13 ∨ p % 28 = 17 := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases mod4 : p % 4 = 1
  · have sign : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have ns : (¬ IsSquare (-7 : ZMod p)) ↔ ¬ IsSquare (p : ZMod 7) := by
      rw [← legendreSym.eq_neg_one_iff',
        legendreSym.quadratic_reciprocity_one_mod_four mod4 (by decide : 7 ≠ 2),
        legendreSym.eq_neg_one_iff']
      norm_num
      constructor
      · intro h s
        exact h (by simpa using sign.mul s)
      · intro h s
        exact h (by simpa using sign.mul s)
    rw [ns, ← ZMod.natCast_mod p 7, check_seven _ (Nat.mod_lt _ (by decide))]
    omega
  · omega

open Polynomial

theorem quartic_sixty_three {p : ℕ} [Fact p.Prime] (mod4 : p % 4 = 1)
    (ns : ¬ IsSquare (-7 : ZMod p)) :
    Irreducible (X^4 - C (63 : ZMod p)) := by
  have sign : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have large : 3 < p := by
    have h := (Fact.out : p.Prime).two_le
    omega
  have unit : ((3 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) large
  norm_num at unit
  have neg : ¬ IsSquare (-63 : ZMod p) := by
    intro sq
    have h := sq.div (show IsSquare ((3 : ZMod p)^2) from ⟨_, pow_two _⟩)
    rw [show (-63 : ZMod p) = -7 * 3^2 by ring, mul_div_cancel_right₀ _ (pow_ne_zero 2 unit)] at h
    exact ns h
  exact quartic_binomial_irreducible (fun s => neg (by simpa using sign.mul s)) neg

#print axioms nonsquare_neg_seven
#print axioms nonsquare_neg_seven_one
#print axioms quartic_sixty_three

end LeanProofs.IPRA.Algebra
