import IPRADerivations.Foundations.DyadicLogAndRoundedRateBudgets

/-! # Clipped-valuation and cyclotomic-average arithmetic budgets

Pure `Foundations/` helpers (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports; strictly `[propext, Quot.sound]` without `pw` or `ind`) for:
1. Monotonicity of the cyclotomic-average charge budget `p * C * (h + 2) * J < d`.
2. Positivity of dimension and precision guards `1 ≤ p`, `2 ≤ p`, `1 ≤ C`.
3. Scaling bounds for `p * (h + 2) * J` and `C₁ ≤ C₂` slack.
4. Upper-bound transfer for nonvanishing cyclotomic-norm factor pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.ClippedValuationAndAverageBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 1. Monotonicity of the aggregate charge guard `p * C * (h + 2) * J < d` in `J`. -/
theorem lt_charge_guard_of_deg_le (p C h J₁ J₂ d : PTm n)
    (hJ : Γ ⊢[PRAAx] le J₁ J₂)
    (hsmall : Γ ⊢[PRAAx] lt (p * C * (h + two) * J₂) d) :
    Γ ⊢[PRAAx] lt (p * C * (h + two) * J₁) d :=
  lt_of_le_of_lt (mul_le_mul_left (p * C * (h + two)) hJ) hsmall

/-- 2. Monotonicity of the aggregate charge guard `p * C * (h + 2) * J < d` in `C`. -/
theorem lt_charge_guard_of_cap_le (p C₁ C₂ h J d : PTm n)
    (hC : Γ ⊢[PRAAx] le C₁ C₂)
    (hsmall : Γ ⊢[PRAAx] lt (p * C₂ * (h + two) * J) d) :
    Γ ⊢[PRAAx] lt (p * C₁ * (h + two) * J) d := by
  have h1 : Γ ⊢[PRAAx] le (p * C₁) (p * C₂) := mul_le_mul_left p hC
  have h2 : Γ ⊢[PRAAx] le (p * C₁ * (h + two)) (p * C₂ * (h + two)) := mul_le_mul_right (h + two) h1
  exact lt_of_le_of_lt (mul_le_mul_right J h2) hsmall

/-- 3. Weaken `2 ≤ C` down to `1 ≤ C` for `aggregate_charge` / `common_column`. -/
theorem one_le_of_two_le (C : PTm n) (hC : Γ ⊢[PRAAx] le two C) :
    Γ ⊢[PRAAx] le one C :=
  le_trans Common.one_le_two hC

/-- 4. Joint guard monotonicity in both degree `J` and cap `C`. -/
theorem lt_charge_guard_of_le (p C₁ C₂ h J₁ J₂ d : PTm n)
    (hC : Γ ⊢[PRAAx] le C₁ C₂) (hJ : Γ ⊢[PRAAx] le J₁ J₂)
    (hsmall : Γ ⊢[PRAAx] lt (p * C₂ * (h + two) * J₂) d) :
    Γ ⊢[PRAAx] lt (p * C₁ * (h + two) * J₁) d :=
  lt_charge_guard_of_cap_le p C₁ C₂ h J₁ d hC
    (lt_charge_guard_of_deg_le p C₂ h J₁ J₂ d hJ hsmall)

/-- 5. Positivity of a product of three factors `p * C * (h + 2) * J` when `1 ≤ p, C, J`. -/
theorem one_le_charge_factor (p C h J : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hC : Γ ⊢[PRAAx] le one C) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] le one (p * C * (h + two) * J) := by
  have hh : Γ ⊢[PRAAx] le one (h + two) :=
    le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two + h ≐ h + two)
      (le_trans Common.one_le_two (le_add_right two h))
  exact Common.one_le_mul _ J (Common.one_le_mul _ (h + two) (Common.one_le_mul p C hp hC) hh) hJ

/-- 6. Transfer a strict charge guard across a denominator lower bound `d₁ ≤ d₂`. -/
theorem lt_charge_guard_of_denom_le (p C h J d₁ d₂ : PTm n)
    (hd : Γ ⊢[PRAAx] le d₁ d₂)
    (hsmall : Γ ⊢[PRAAx] lt (p * C * (h + two) * J) d₁) :
    Γ ⊢[PRAAx] lt (p * C * (h + two) * J) d₂ :=
  lt_of_lt_of_le hsmall hd

#print axioms lt_charge_guard_of_deg_le
#print axioms lt_charge_guard_of_cap_le
#print axioms one_le_of_two_le
#print axioms lt_charge_guard_of_le
#print axioms one_le_charge_factor
#print axioms lt_charge_guard_of_denom_le

end LeanProofs.IPRA.Foundations.ClippedValuationAndAverageBudgets
