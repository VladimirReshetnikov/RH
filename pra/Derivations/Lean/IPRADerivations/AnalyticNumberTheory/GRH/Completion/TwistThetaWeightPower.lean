import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.PowerTactics

/-! Exponent-cleared interpolation of the two rational bounds for a
theta weight. The intermediate exponent is a fraction in [0, 2],
represented only by its natural numerator and denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWeightPower

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cleared unit and inverse-square bounds for C/D at the argument A/B. -/
abbrev weightBounds (A B C D : PTm n) : Fm PTm n :=
  le one D ⋏ (le C D ⋏ le (A*A*C) (B*B*D))

ipra_subst weightBounds [one, PTm.subst_succ, PTm.subst_zero]

private theorem split_power (A C k e t : PTm n)
    (split : Γ ⊢[PRAAx] two*k ≐ e+t) :
    Γ ⊢[PRAAx] pw (A*A*C) k ≐ pw A t*(pw A e*pw C k) := by
  have doubled : Γ ⊢[PRAAx] pw (A*A*C) k ≐ pw A (two*k)*pw C k := by
    ipra_pow_eq
  ipra_rw [doubled, split, pw_add A e t]
  ipra_ring

/-- If a nonnegative weight C/D is at most 1 and its product with
(A/B)² is at most 1, then (A/B)^e · (C/D)^k is at most 1 for e≤2k. -/
theorem interpolate (A B C D k e : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (unitBound : Γ ⊢[PRAAx] le C D)
    (squareBound : Γ ⊢[PRAAx] le (A*A*C) (B*B*D))
    (hexponent : Γ ⊢[PRAAx] le e (two*k)) :
    Γ ⊢[PRAAx] le (pw A e*pw C k) (pw B e*pw D k) := by
  ipra_rcases (lt_or_le B A) as large | small with [hB, unitBound, squareBound, hexponent]
  · let Δ := lt B A :: Γ
    let t := monus (two*k) e
    have split := eq_add_of_le hexponent
    have baseOrder := le_of_lt large
    have paid : Δ ⊢[PRAAx] le (pw (A*A*C) k) (pw (B*B*D) k) := by
      ipra_pow_le with [squareBound]
    have tailOrder : Δ ⊢[PRAAx] le (pw B t) (pw A t) := by
      ipra_pow_le with [baseOrder]
    exact Common.mul_cancel_le (pw_one_le (le_trans hB baseOrder) t)
      (le_trans (le_congr (split_power A C k e t split) (split_power B D k e t split) paid)
        (mul_le_mul_right (pw B e*pw D k) tailOrder))
  · exact Common.mul_le_mul (by ipra_pow_le with [small]) (by ipra_pow_le with [unitBound])

/-- Apply the same power interpolation to any certified weight. -/
theorem interpolate_of_bounds (A B C D k e : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] weightBounds A B C D)
    (hexponent : Γ ⊢[PRAAx] le e (two*k)) :
    Γ ⊢[PRAAx] le (pw A e*pw C k) (pw B e*pw D k) :=
  interpolate A B C D k e hB bounds.andE₂.andE₁ bounds.andE₂.andE₂ hexponent

#print axioms interpolate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWeightPower
