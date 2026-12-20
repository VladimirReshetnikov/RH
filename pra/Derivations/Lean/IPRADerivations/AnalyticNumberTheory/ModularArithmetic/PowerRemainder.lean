import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Header

/-! Reducing a remainder to a smaller power of the same positive base. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_factor_of_le (b : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] pw b j ≐ pw b i * pw b (monus j i) :=
  (congrAp2 powF (eq_add_of_le h) (.eqRefl b)).eqTrans (pw_add b i (monus j i))

theorem rem_rem_power {b i j x : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] rem (rem x (pw b j)) (pw b i) ≐ rem x (pw b i) := by
  have pos := Common.pos_of_one_le hb
  exact Division.rem_rem_of_mul (Common.pos_pw pos i) (Common.pos_pw pos j) (power_factor_of_le b h)

#print axioms power_factor_of_le
#print axioms rem_rem_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
