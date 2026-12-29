import IPRADerivations.Foundations.ReserveClockAndExceptionBounds

/-! # Power commutation, zero-slack cleared bounds, and unit-power helpers

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) collecting general exponent-commutation identities, zero-slack cleared
fraction inequalities, unit-base power simplification, and paired power
denominator positivity at arbitrary arity `n`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.PowerCommutationAndZeroSlack

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Nested natural powers commute: `(a^s)^m = (a^m)^s`. -/
theorem pw_comm (a s m : PTm n) :
    Γ ⊢[PRAAx] pw (pw a s) m ≐ pw (pw a m) s :=
  (pw_pow a s m).eqTrans ((congrAp2 powF (mul_comm s m) (.eqRefl a)).eqTrans (pw_pow a m s).eqSymm)

/-- Zero-slack cleared fraction bound for scaling `A/B` by a solver unit `u`. -/
theorem zero_slack_cleared_le (A B u : PTm n) :
    Γ ⊢[PRAAx] le (A * (B * u)) ((A * u + zero * B) * B) :=
  le_congr (by ipra_ring) (by ipra_ring) (le_refl (A * B * u))

/-- Positivity of the zero-slack scaled denominator `B * u`. -/
theorem zero_slack_den_pos (B u : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] le one (B * u) :=
  Common.one_le_mul _ _ hB hu

/-- Every natural power of `one` equals `one`. -/
theorem pw_one_base (k : PTm n) :
    Γ ⊢[PRAAx] pw one k ≐ one :=
  (congrAp2 powF (.eqRefl k) (pw_zero one).eqSymm).eqTrans
    ((pw_pow one zero k).eqTrans
      ((congrAp2 powF (zero_mul k) (.eqRefl one)).eqTrans (pw_zero one)))

/-- Embed a plain natural inequality `A ≤ B` as a cleared unit-denominator bound `A * 1 ≤ 1 * B`. -/
theorem le_mul_one_of_le (A B : PTm n) (h : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le (A * one) (one * B) :=
  le_congr (Common.mul_one_right A).eqSymm (one_mul B).eqSymm h

/-- Rewrite a cleared unit-denominator bound to use `1^k` on both sides. -/
theorem unit_power_cleared_le (S D k : PTm n) (h : Γ ⊢[PRAAx] le (S * one) (one * D)) :
    Γ ⊢[PRAAx] le (S * pw one k) (pw one k * D) :=
  le_congr (congrMul (.eqRefl S) (pw_one_base k).eqSymm)
    (congrMul (pw_one_base k).eqSymm (.eqRefl D)) h

/-- Paired positivity for two powers `B^s` and `B^m` of a positive denominator `B ≥ 1`. -/
theorem pw_den_pos_pair (B s m : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (pw B s) ⋏ le one (pw B m) :=
  .andI (pw_one_le hB s) (pw_one_le hB m)

#print axioms pw_comm
#print axioms zero_slack_cleared_le
#print axioms zero_slack_den_pos
#print axioms pw_one_base
#print axioms le_mul_one_of_le
#print axioms unit_power_cleared_le
#print axioms pw_den_pos_pair

end LeanProofs.IPRA.Foundations.PowerCommutationAndZeroSlack
