import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-! Powers of a base at least two exceed their exponent, so reducing
any number at most that exponent leaves the number unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_power_of_le_exponent {p y k : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hy : Γ ⊢[PRAAx] le y k) : Γ ⊢[PRAAx] rem y (pw p k) ≐ y :=
  (Division.div_mod_of_lt (Common.pos_pw (Common.pos_of_two_le hp) k)
    (lt_of_le_of_lt hy (Valuation.lt_pw hp k))).andE₂

theorem visible_self (p y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem y (pw p (succ (succ y))) ≐ y :=
  rem_power_of_le_exponent hp.andE₁ (le_trans (le_succ_self _) (le_succ_self _))

#print axioms rem_power_of_le_exponent
#print axioms visible_self

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
