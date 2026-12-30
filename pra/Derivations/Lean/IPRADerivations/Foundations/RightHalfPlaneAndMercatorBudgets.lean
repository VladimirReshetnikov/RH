import IPRADerivations.Foundations.CyclotomicLineAndHornerBudgets

/-! # Right-half-plane logarithm and Mercator arithmetic budgets

Pure `Foundations/` helpers (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports; strictly `[propext, Quot.sound]` without `pw` or `ind`) for:
1. Cross-multiplication normalization for compact right-half-plane majorants (`denom = 1`).
2. Cross-multiplication normalization for half-disk majorants (`2 / 1`).
3. Monotonicity of factorial-power majorant cross bounds.
4. Radius slack for compact right-half-plane majorants.
5. Positivity preservation under right multiplication by `one`.
6. Relative-step guard monotonicity `4 * H₁ ≤ A` from `H₁ ≤ H₂` and `4 * H₂ ≤ A`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.RightHalfPlaneAndMercatorBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 1. Normalize a compact right-half-plane cross bound to denominator `one`. -/
theorem le_compact_log_cross (E D R U_t V_t : PTm n)
    (h : Γ ⊢[PRAAx] le ((E + D * R) * V_t) (U_t * D)) :
    Γ ⊢[PRAAx] le ((E * one + D * R) * V_t) (U_t * (D * one)) :=
  le_congr
    (by ipra_ring : Γ ⊢[PRAAx] (E + D * R) * V_t ≐ (E * one + D * R) * V_t)
    (by ipra_ring : Γ ⊢[PRAAx] U_t * D ≐ U_t * (D * one))
    h

/-- 2. Normalize a half-disk logarithm cross bound (`2 / 1`). -/
theorem le_half_disk_log_cross (E D U_t V_t : PTm n)
    (h : Γ ⊢[PRAAx] le ((E + two * D) * V_t) (U_t * D)) :
    Γ ⊢[PRAAx] le ((E * one + D * two) * V_t) (U_t * (D * one)) :=
  le_congr
    (by ipra_ring : Γ ⊢[PRAAx] (E + two * D) * V_t ≐ (E * one + D * two) * V_t)
    (by ipra_ring : Γ ⊢[PRAAx] U_t * D ≐ U_t * (D * one))
    h

/-- 3. Weaken a factorial-power logarithm cross bound across `N₁ ≤ N₂`. -/
theorem le_factorial_power_cross_of_slack (E D D_s N₁ N₂ U_t V_t : PTm n)
    (hN : Γ ⊢[PRAAx] le N₁ N₂)
    (h : Γ ⊢[PRAAx] le ((E * D_s + D * N₂) * V_t) (U_t * (D * D_s))) :
    Γ ⊢[PRAAx] le ((E * D_s + D * N₁) * V_t) (U_t * (D * D_s)) := by
  have h1 : Γ ⊢[PRAAx] le (D * N₁) (D * N₂) := mul_le_mul_left D hN
  have h2 : Γ ⊢[PRAAx] le (E * D_s + D * N₁) (E * D_s + D * N₂) := add_le_add_left (E * D_s) h1
  exact le_trans (mul_le_mul_right V_t h2) h

/-- 4. Weaken a compact right-half-plane cross bound across `R₁ ≤ R₂`. -/
theorem le_compact_radius_slack (E D R₁ R₂ U_t V_t : PTm n)
    (hR : Γ ⊢[PRAAx] le R₁ R₂)
    (h : Γ ⊢[PRAAx] le ((E + D * R₂) * V_t) (U_t * D)) :
    Γ ⊢[PRAAx] le ((E + D * R₁) * V_t) (U_t * D) := by
  have h1 : Γ ⊢[PRAAx] le (D * R₁) (D * R₂) := mul_le_mul_left D hR
  have h2 : Γ ⊢[PRAAx] le (E + D * R₁) (E + D * R₂) := add_le_add_left E h1
  exact le_trans (mul_le_mul_right V_t h2) h

/-- 5. Positivity preserved under multiplication by `one`. -/
theorem one_le_mul_right_one (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (D * one) :=
  le_congr (.eqRefl one) (Common.mul_one_right D).eqSymm hD

/-- 6. Relative-step guard monotonicity `H₁ ≤ H₂ ∧ 4 * H₂ ≤ A → 4 * H₁ ≤ A`. -/
theorem le_four_mul_of_le (H₁ H₂ A : PTm n)
    (hH : Γ ⊢[PRAAx] le H₁ H₂) (hA : Γ ⊢[PRAAx] le (num 4 * H₂) A) :
    Γ ⊢[PRAAx] le (num 4 * H₁) A :=
  le_trans (mul_le_mul_left (num 4) hH) hA

#print axioms le_compact_log_cross
#print axioms le_half_disk_log_cross
#print axioms le_factorial_power_cross_of_slack
#print axioms le_compact_radius_slack
#print axioms one_le_mul_right_one
#print axioms le_four_mul_of_le

end LeanProofs.IPRA.Foundations.RightHalfPlaneAndMercatorBudgets
