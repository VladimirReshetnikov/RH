import IPRADerivations.Foundations.ApproxNormAndCompanionBudgets

/-! # Characteristic-polynomial and evaluation-residual arithmetic budgets

Pure `Foundations/` helpers (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports; strictly `[propext, Quot.sound]` without `pw` or `ind`) for:
1. Monotone denominator products `1 ≤ Q * R` and triple products
   `1 ≤ ((Q * R) * 1) * (V_m * 1)`.
2. Cleared triangle-radius cross bounds matching `distance_triangle_common_factor`
   for matrix-pairing evaluation residuals.
3. Slack weakening for error budgets and upper numerator caps.
4. Bilinear additive monotonicity and signed subtraction-to-addition transfer. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.CharacteristicAndResidualBudgets

open_ipra
open _root_.LeanProofs.IPRA.Foundations.ApproxNormAndCompanionBudgets (one_le_mul_mul_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 1. Product of two positive denominators (`≥ 1`) is at least `1`. -/
theorem one_le_mul_of_one_le (Q R : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le one (Q * R) :=
  Common.one_le_mul Q R hQ hR

/-- 2. Normalized triple denominator product for `distance_triangle_common_factor`. -/
theorem one_le_mul_triple_one (Q R V_m : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hR : Γ ⊢[PRAAx] le one R) (hVm : Γ ⊢[PRAAx] le one V_m) :
    Γ ⊢[PRAAx] le one (((Q * R) * one) * (V_m * one)) :=
  le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] (Q * R) * V_m * one ≐ ((Q * R) * one) * (V_m * one))
    (one_le_mul_mul_one (Q * R) V_m (one_le_mul_of_one_le Q R hQ hR) hVm)

/-- 3. Adapt a cleared residual cross bound to the `distance_triangle_common_factor` normal form. -/
theorem le_residual_radius_cross (P B Q R U_m V_m U_t V_t : PTm n)
    (h : Γ ⊢[PRAAx] le (((P * B) * V_m + U_m * (Q * R)) * V_t) (U_t * ((Q * R) * V_m))) :
    Γ ⊢[PRAAx] le (((P * B) * (V_m * one) + U_m * ((Q * R) * one)) * V_t)
      (U_t * (((Q * R) * one) * (V_m * one))) :=
  le_congr
    (by ipra_ring : Γ ⊢[PRAAx]
      ((P * B) * V_m + U_m * (Q * R)) * V_t ≐
      ((P * B) * (V_m * one) + U_m * ((Q * R) * one)) * V_t)
    (by ipra_ring : Γ ⊢[PRAAx]
      U_t * ((Q * R) * V_m) ≐
      U_t * (((Q * R) * one) * (V_m * one)))
    h

/-- 4. Weaken both the residual budget `P * B ≤ E_err` and the pairing numerator `U_m ≤ U_cap`. -/
theorem le_residual_cross_of_slack (P B E_err Q R U_m U_cap V_m U_t V_t : PTm n)
    (hE : Γ ⊢[PRAAx] le (P * B) E_err)
    (hU : Γ ⊢[PRAAx] le U_m U_cap)
    (hcross : Γ ⊢[PRAAx] le ((E_err * V_m + U_cap * (Q * R)) * V_t) (U_t * ((Q * R) * V_m))) :
    Γ ⊢[PRAAx] le (((P * B) * V_m + U_m * (Q * R)) * V_t) (U_t * ((Q * R) * V_m)) := by
  have h1 := add_le_add_right (U_m * (Q * R)) (mul_le_mul_right V_m hE)
  have h2 := add_le_add_left (E_err * V_m) (mul_le_mul_right (Q * R) hU)
  exact le_trans (mul_le_mul_right V_t (le_trans h1 h2)) hcross

/-- 5. Linear monotonicity of `a * x + b * y` in both left factors. -/
theorem le_mul_add_mul_of_bounds (a b c d x y : PTm n)
    (hac : Γ ⊢[PRAAx] le a c) (hbd : Γ ⊢[PRAAx] le b d) :
    Γ ⊢[PRAAx] le (a * x + b * y) (c * x + d * y) :=
  le_trans (add_le_add_right (b * y) (mul_le_mul_right x hac))
    (add_le_add_left (c * x) (mul_le_mul_right y hbd))

/-- 6. Signed transfer `x ≤ y - z → x + z ≤ y` for residual/cancellation budgets. -/
theorem zle_add_of_zle_sub (x y z : ZT n)
    (h : Γ ⊢[PRAAx] zle x (y - z)) :
    Γ ⊢[PRAAx] zle (x + z) y := by
  ipra_zle zsl h

#print axioms one_le_mul_of_one_le
#print axioms one_le_mul_triple_one
#print axioms le_residual_radius_cross
#print axioms le_residual_cross_of_slack
#print axioms le_mul_add_mul_of_bounds
#print axioms zle_add_of_zle_sub

end LeanProofs.IPRA.Foundations.CharacteristicAndResidualBudgets
