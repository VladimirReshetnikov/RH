import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerCancellation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! # Divisibility from two congruences with a shared factor

Eliminate the intermediate term before cancelling the common scalar.
This only needs one digit of precision beyond its exponent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If a·y is a multiple of c modulo p^k and c·b is p times a·y,
then b vanishes modulo p whenever 0 < c < p^k. -/
theorem dvd_of_scaled_pair (p k c a y z b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c)
    (small : Γ ⊢[PRAAx] lt c (pw p k))
    (h₁ : Γ ⊢[PRAAx] rem (a * y) (pw p k) ≐ rem (c * z) (pw p k))
    (h₂ : Γ ⊢[PRAAx] rem (c * b) (pw p k) ≐ rem (p * a * y) (pw p k)) :
    Γ ⊢[PRAAx] dvd p b := by
  have positive := Common.pos_of_one_le (le_trans hc (le_of_lt small))
  have pass := rem_mul_right_congr p positive h₁
  have same : Γ ⊢[PRAAx] rem (c * b) (pw p k) ≐ rem (c * (z * p)) (pw p k) := by
    refine h₂.eqTrans (Prf.eqTrans ?_ (pass.eqTrans (congrAp2 remF (mul_assoc _ _ _) (.eqRefl _))))
    exact congrAp2 remF ((mul_assoc _ _ _).eqTrans (mul_comm _ _)) (.eqRefl _)
  exact (cancel_small_scalar _ _ _ _ _ hp hc small same).eqTrans
    (dvd_of_eq' (prime_eq_succ_pred hp) (mul_comm z p))

theorem dvd_of_power_pair (p k i y z b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i k)
    (h₁ : Γ ⊢[PRAAx] rem (p * y) (pw p k) ≐ rem (pw p i * z) (pw p k))
    (h₂ : Γ ⊢[PRAAx] rem (pw p i * b) (pw p k) ≐ rem (pw p two * y) (pw p k)) :
    Γ ⊢[PRAAx] dvd p b := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) i
  refine dvd_of_scaled_pair p k (pw p i) p y z b hp pos (WeightedMangoldt.pw_lt_exp hp.andE₁ hi) h₁ ?_
  exact h₂.eqTrans (congrAp2 remF (congrMul (Common.pw_two _) (.eqRefl _)) (.eqRefl _))

theorem dvd_of_power_pair_double (p d i y z b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] le i d)
    (h₁ : Γ ⊢[PRAAx] rem (p * y) (pw p (d + d)) ≐ rem (pw p i * z) (pw p (d + d)))
    (h₂ : Γ ⊢[PRAAx] rem (pw p i * b) (pw p (d + d)) ≐ rem (pw p two * y) (pw p (d + d))) :
    Γ ⊢[PRAAx] dvd p b := by
  refine dvd_of_power_pair _ _ _ _ _ _ hp ?_ h₁ h₂
  refine le_trans (Common.succ_le_succ hi) ?_
  exact le_congr ((add_succ _ _).eqTrans (congrSucc (add_zero _))) (.eqRefl _) (add_le_add_left d hd)

#print axioms dvd_of_scaled_pair
#print axioms dvd_of_power_pair
#print axioms dvd_of_power_pair_double

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation
