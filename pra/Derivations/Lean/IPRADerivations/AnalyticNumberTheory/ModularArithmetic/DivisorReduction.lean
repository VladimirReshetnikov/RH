import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.BinderTactics

/-! Divisibility after changing the sign of a residue representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_sub' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divisor_of_difference (p Q c : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] dvd p Q) (hc : Γ ⊢[PRAAx] dvd p c) (bound : Γ ⊢[PRAAx] le c Q) :
    Γ ⊢[PRAAx] dvd p (monus Q c) := by
  have split := (eq_add_of_le bound).eqTrans (add_comm _ _)
  exact dvd_sub' (Common.pos_of_one_le hp) (dvd_congr split hQ) hc

theorem divisor_of_negative (p Q c : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (hdiv : Γ ⊢[PRAAx] dvd p Q)
    (hc : Γ ⊢[PRAAx] dvd p c) (bound : Γ ⊢[PRAAx] le c Q) :
    Γ ⊢[PRAAx] dvd p (rem (monus Q c) Q) := by
  have pos := Common.pos_of_one_le hp
  exact (Division.rem_rem_of_mul pos (Common.pos_of_one_le hQ) (eq_of_dvd' pos hdiv)).eqTrans
    (divisor_of_difference _ _ _ hp hdiv hc bound)

theorem base_divides_power (p k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] le one k) : Γ ⊢[PRAAx] dvd p (pw p k) :=
  dvd_congr_left (pw_one p) (WeightedMangoldt.pw_dvd_pw hp hk)

#print axioms divisor_of_difference
#print axioms divisor_of_negative
#print axioms base_divides_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
