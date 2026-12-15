import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # Dyadic denominators modulo odd prime powers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem odd_prime_dyadic_unit (p r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    Γ ⊢[PRAAx] neg (dvd p (pw two r)) := by
  apply prime_not_dvd_power _ _ _ hp
  have small := Euler.rem_small hp.andE₁ (PhiLower.three_le_of_odd_prime hp odd)
  exact .impI (succ_ne_zero' _ (small.wk.eqSymm.eqTrans Prf.hyp0))

theorem dyadic_inverse (p k : PTm n) (r : ℕ) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    let m : PTm n := num (2 ^ r)
    Γ ⊢[PRAAx] rem (primePowerInverse p k m * m) (pw p k) ≐ one := by
  refine prime_power_inverse _ _ _ hp hk (.impI ?_)
  exact (odd_prime_dyadic_unit p (num r) hp odd).wk.impE
    ((congrAp2 remF (pw_numeral 2 r) (.eqRefl p)).eqTrans Prf.hyp0)

#print axioms odd_prime_dyadic_unit
#print axioms dyadic_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
