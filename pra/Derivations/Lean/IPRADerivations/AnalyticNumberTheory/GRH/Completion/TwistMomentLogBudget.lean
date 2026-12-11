import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure
import IPRADerivations.Core.Division
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.Powers

/-!
# An integer logarithm budget for the quadratic-family moment

A quadratic character sum bound expressed using dyadic intervals has a factor
of the form `j+2` at a modulus above `2^j`. Raising that factor to a positive
integer power absorbs it into the modulus with an explicit constant.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistMomentLogBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Division (quo_mul_le lt_mul_succ_quo)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `(j+2)^d ≤ (d+1)^d · 2^j` for positive `d`. -/
theorem dyadic_log_power (j d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (pw (succ (succ j)) d) (pw (succ d) d * pw two j) := by
  let r := quo j d
  have positive := Common.pos_of_one_le hd
  have hr : Γ ⊢[PRAAx] le (r*d) j := quo_mul_le positive
  have next : Γ ⊢[PRAAx] le (succ j) (d*succ r) := lt_mul_succ_quo positive
  have upper := le_trans next (mul_le_mul_left d (RationalClosure.succ_le_two_pow r))
  have powPos : Γ ⊢[PRAAx] le one (pw two r) := pw_one_le Common.one_le_two r
  have small : Γ ⊢[PRAAx] le (succ (succ j)) (succ d*pw two r) := by
    ipra_le sl upper + sl powPos
  have expanded : Γ ⊢[PRAAx] pw (succ d*pw two r) d ≐ pw (succ d) d*pw two (r*d) :=
    (pw_mul_bases (succ d) (pw two r) d).eqTrans (congrMul (.eqRefl _) (pw_pow two r d))
  exact le_trans (le_congr (.eqRefl _) expanded (pw_le_pw d small))
    (mul_le_mul_left (pw (succ d) d) (pw_le_pw_exp Common.one_le_two hr))

/-- Use the same bound when the actual modulus is supplied with its dyadic lower bound. -/
theorem log_power_of_dyadic_lower (m j d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le (pw two j) m) :
    Γ ⊢[PRAAx] le (pw (succ (succ j)) d) (pw (succ d) d*m) :=
  le_trans (dyadic_log_power j d hd) (mul_le_mul_left (pw (succ d) d) hm)

#print axioms dyadic_log_power
#print axioms log_power_of_dyadic_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistMomentLogBudget
