import IPRADerivations.Foundations.ClippedValuationAndAverageBudgets

/-! # Cyclotomic-line and matrix-Horner arithmetic budgets

Pure `Foundations/` helpers (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports; strictly `[propext, Quot.sound]` without `pw` or `ind`) for:
1. Three-step transitivity of `le` and strict-upper-bound chaining `lt h A ≤ B ≤ H`.
2. Pairwise weakening `2 ≤ N₁, N₂ → 1 ≤ N₁ ∧ 1 ≤ N₂`.
3. Precision doubling guard `1 ≤ C → 2 ≤ 2 * (2 * C)`.
4. Interval widening `1 ≤ j ≤ M₁ ≤ M₂ → 1 ≤ j ≤ M₂`.
5. Two-step positivity propagation `1 ≤ a ≤ b ≤ c → 1 ≤ c`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.CyclotomicLineAndHornerBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 1. Three-step transitivity of `≤`. -/
theorem le_trans_three (a b c d : PTm n)
    (h₁ : Γ ⊢[PRAAx] le a b) (h₂ : Γ ⊢[PRAAx] le b c) (h₃ : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le a d :=
  le_trans h₁ (le_trans h₂ h₃)

/-- 2. Chain a strict bound across two weak upper bounds. -/
theorem lt_of_lt_le_le (h A B H : PTm n)
    (h₀ : Γ ⊢[PRAAx] lt h A) (h₁ : Γ ⊢[PRAAx] le A B) (h₂ : Γ ⊢[PRAAx] le B H) :
    Γ ⊢[PRAAx] lt h H :=
  lt_of_lt_of_le h₀ (le_trans h₁ h₂)

/-- 3. Weaken a pair of `2 ≤ N` bounds to `1 ≤ N`. -/
theorem one_le_pair_of_two_le (N₁ N₂ : PTm n)
    (h₁ : Γ ⊢[PRAAx] le two N₁) (h₂ : Γ ⊢[PRAAx] le two N₂) :
    Γ ⊢[PRAAx] le one N₁ ⋏ le one N₂ :=
  .andI (le_trans Common.one_le_two h₁) (le_trans Common.one_le_two h₂)

/-- 4. Quadrupling precision guard `1 ≤ C → 2 ≤ 2 * (2 * C)`. -/
theorem two_le_four_mul (C : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le two (two * (two * C)) := by
  have h1 : Γ ⊢[PRAAx] le two (two * C) :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hC)
  have h2 : Γ ⊢[PRAAx] le (two * two) (two * (two * C)) := mul_le_mul_left two h1
  have h0 : Γ ⊢[PRAAx] le two (two * two) := by
    have : Γ ⊢[PRAAx] two * two ≐ two + two := by ipra_ring
    exact le_congr (.eqRefl two) this.eqSymm (le_add_right two two)
  exact le_trans h0 h2

/-- 5. Widen a positive index interval `1 ≤ j ≤ M₁` to `1 ≤ j ≤ M₂`. -/
theorem le_interval_widen (j M₁ M₂ : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (h₁ : Γ ⊢[PRAAx] le j M₁) (h₂ : Γ ⊢[PRAAx] le M₁ M₂) :
    Γ ⊢[PRAAx] le one j ⋏ le j M₂ :=
  .andI hj (le_trans h₁ h₂)

/-- 6. Propagate positivity across two weak inequalities. -/
theorem one_le_of_le_and_one_le (a b c : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (h₁ : Γ ⊢[PRAAx] le a b) (h₂ : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le one c :=
  le_trans_three one a b c ha h₁ h₂

#print axioms le_trans_three
#print axioms lt_of_lt_le_le
#print axioms one_le_pair_of_two_le
#print axioms two_le_four_mul
#print axioms le_interval_widen
#print axioms one_le_of_le_and_one_le

end LeanProofs.IPRA.Foundations.CyclotomicLineAndHornerBudgets
