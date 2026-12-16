import IPRADerivations.Foundations.PowerTactics

/-! # A ninth-power bound from two square estimates

If k² and n² are at most x, then kn ≤ x. Four more copies of
the bound on n² give k n⁹ ≤ x⁵. Reserving two units of k pays
for the subtraction of 2n. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {x m ρ r : PTm n}

theorem ninth_of_squares {k a : PTm n}
    (hk : Γ ⊢[PRAAx] le (k * k) x) (ha : Γ ⊢[PRAAx] le (a * a) x) :
    Γ ⊢[PRAAx] le (k * pw a (num 9)) (pw x (num 5)) := by
  have step : Γ ⊢[PRAAx] le (k * a) x :=
    Common.le_of_sq_le (le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul hk ha))
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (Common.mul_le_mul step (pw_le_pw (num 4) ha))

theorem ninth_power (hx : Γ ⊢[PRAAx] le (num 62501 * num 62501) x)
    (hm : Γ ⊢[PRAAx] le (m * m) (num 4 * x)) (e : Γ ⊢[PRAAx] m ≐ two * ρ + two)
    (hr : Γ ⊢[PRAAx] le (pw x (num 5)) r) :
    Γ ⊢[PRAAx] le (num 32000 * pw (succ ρ) (num 9)) (monus (succ r) m) := by
  have k : Γ ⊢[PRAAx] le (num 32002) (num 62501) := OrderTactics.num_le_num (by decide)
  have sq : Γ ⊢[PRAAx] le (succ ρ * succ ρ) x := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!)
    exact le_congr ((congrMul e e).eqTrans (by ipra_ring)) (.eqRefl _) hm
  have bound := le_trans (ninth_of_squares (le_trans (Common.mul_le_mul k k) hx) sq) hr
  have small : Γ ⊢[PRAAx] le (succ ρ) (pw (succ ρ) (num 9)) := le_base_pw (by ipra_le!)
  have paid : Γ ⊢[PRAAx] le (num 32000 * pw (succ ρ) (num 9) + m) (succ r) := by
    ipra_le! with [bound,small,e]
  have cost := le_trans (le_add_left _ _) paid
  exact le_of_add_le_add_right (le_congr (.eqRefl _) ((eq_add_of_le cost).eqTrans (add_comm _ _)) paid)

#print axioms ninth_of_squares
#print axioms ninth_power

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
