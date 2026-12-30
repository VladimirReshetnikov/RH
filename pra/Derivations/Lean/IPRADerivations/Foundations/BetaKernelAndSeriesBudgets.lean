import IPRADerivations.Foundations.RightHalfPlaneAndMercatorBudgets

/-! # Beta-kernel and series arithmetic budgets

Pure `Foundations/` helpers (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports; strictly `[propext, Quot.sound]` without `pw` or `ind`) written in the
exact `norm_from_distance` factor order `E * D₂ + C * D₁`:
1. Cross-bound normalization for harmonic-prefix majorants (`denom = 1`).
2. Numerator slack for reciprocal-square-prefix majorants (`2 * C₁ ≤ 2 * C₂`).
3. Two-parameter slack for harmonic-prefix majorants (`A₁ ≤ A₂`, `L₁ ≤ L₂`).
4. Positivity of triple products `1 ≤ b * b * N * u`.
5. Positivity of binary products `1 ≤ a * b`.
6. Error-term slack for beta-remainder majorants (`E₁ ≤ E₂`). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.BetaKernelAndSeriesBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 1. Normalize a harmonic-prefix cross bound to denominator `one` in `norm_from_distance` order. -/
theorem le_harmonic_prefix_cross (E D_e A L U_t V_t : PTm n)
    (h : Γ ⊢[PRAAx] le ((E + A * (one + L) * D_e) * V_t) (U_t * D_e)) :
    Γ ⊢[PRAAx] le ((E * one + A * (one + L) * D_e) * V_t) (U_t * (D_e * one)) :=
  le_congr
    (by ipra_ring : Γ ⊢[PRAAx] (E + A * (one + L) * D_e) * V_t ≐ (E * one + A * (one + L) * D_e) * V_t)
    (by ipra_ring : Γ ⊢[PRAAx] U_t * D_e ≐ U_t * (D_e * one))
    h

/-- 2. Numerator slack for a reciprocal-square-prefix cross bound (`C₁ ≤ C₂`). -/
theorem le_recip_square_prefix_cross (E D_e D C₁ C₂ U_t V_t : PTm n)
    (hC : Γ ⊢[PRAAx] le C₁ C₂)
    (h : Γ ⊢[PRAAx] le ((E * D + two * C₂ * D_e) * V_t) (U_t * (D_e * D))) :
    Γ ⊢[PRAAx] le ((E * D + two * C₁ * D_e) * V_t) (U_t * (D_e * D)) := by
  have h1 : Γ ⊢[PRAAx] le (two * C₁ * D_e) (two * C₂ * D_e) :=
    mul_le_mul_right D_e (mul_le_mul_left two hC)
  exact le_trans (mul_le_mul_right V_t (add_le_add_left (E * D) h1)) h

/-- 3. Two-parameter slack for a harmonic-prefix cross bound (`A₁ ≤ A₂`, `L₁ ≤ L₂`). -/
theorem le_harmonic_prefix_slack (E D_e A₁ A₂ L₁ L₂ U_t V_t : PTm n)
    (hA : Γ ⊢[PRAAx] le A₁ A₂) (hL : Γ ⊢[PRAAx] le L₁ L₂)
    (h : Γ ⊢[PRAAx] le ((E + A₂ * (one + L₂) * D_e) * V_t) (U_t * D_e)) :
    Γ ⊢[PRAAx] le ((E + A₁ * (one + L₁) * D_e) * V_t) (U_t * D_e) := by
  have h1 : Γ ⊢[PRAAx] le (one + L₁) (one + L₂) := add_le_add_left one hL
  have h2 : Γ ⊢[PRAAx] le (A₁ * (one + L₁)) (A₂ * (one + L₂)) :=
    le_trans (mul_le_mul_left A₁ h1) (mul_le_mul_right (one + L₂) hA)
  have h3 : Γ ⊢[PRAAx] le (A₁ * (one + L₁) * D_e) (A₂ * (one + L₂) * D_e) :=
    mul_le_mul_right D_e h2
  exact le_trans (mul_le_mul_right V_t (add_le_add_left E h3)) h

/-- 4. Positivity of `b * b * N * u` from `1 ≤ b, N, u`. -/
theorem one_le_mul_three_pos (b N u : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] le one (b * b * N * u) :=
  Common.one_le_mul _ u (Common.one_le_mul _ N (Common.one_le_mul b b hb hb) hN) hu

/-- 5. Positivity of a binary product `a * b` from `1 ≤ a, b`. -/
theorem one_le_mul_pair_pos (a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) :=
  Common.one_le_mul a b ha hb

/-- 6. Error-term slack for a beta-remainder cross bound (`E₁ ≤ E₂`). -/
theorem le_beta_remainder_slack (E₁ E₂ D_e D_s N_s U_t V_t : PTm n)
    (hE : Γ ⊢[PRAAx] le E₁ E₂)
    (h : Γ ⊢[PRAAx] le ((E₂ * D_s + N_s * D_e) * V_t) (U_t * (D_e * D_s))) :
    Γ ⊢[PRAAx] le ((E₁ * D_s + N_s * D_e) * V_t) (U_t * (D_e * D_s)) :=
  le_trans (mul_le_mul_right V_t (add_le_add_right (N_s * D_e) (mul_le_mul_right D_s hE))) h

#print axioms le_harmonic_prefix_cross
#print axioms le_recip_square_prefix_cross
#print axioms le_harmonic_prefix_slack
#print axioms one_le_mul_three_pos
#print axioms one_le_mul_pair_pos
#print axioms le_beta_remainder_slack

end LeanProofs.IPRA.Foundations.BetaKernelAndSeriesBudgets
