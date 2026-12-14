import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.DyadicGain
import IPRADerivations.Core.InductTactics

/-! # Cancelling a small scalar modulo a prime power

If p^k divides c·x with 0 < c < p^k, then p divides x. Otherwise
x is coprime to the whole prime power and Gauss's lemma would force
p^k to divide c. Applying this to the difference of two terms loses
precision down to p without computing the valuation of the scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one gauss dvd_le' eq_of_dvd')
open LeanProofs.IPRA.Foundations.ChineseRemainder (dvd_of_rem_eq)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_dvd_of_small_factor (p k c x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (small : Γ ⊢[PRAAx] lt c (pw p k))
    (h : Γ ⊢[PRAAx] dvd (pw p k) (c*x)) :
    Γ ⊢[PRAAx] dvd p x := by
  ipra_cases (eq_or_ne (rem x p) zero) as [divides,miss] with [hp,hc,small,h]
  · exact divides
  have hx : neg (rem x p ≐ zero) :: Γ ⊢[PRAAx] x ≐ succ (pred x) := by
    ipra_cases (zero_or_succ x) as [z,pos] with [miss]
    · exact .botE _ (miss.impE ((congrAp2 remF z (.eqRefl p)).eqTrans (rem_zero p)))
    · exact pos
  have hm := Common.pos_of_one_le (le_trans hc (le_of_lt small))
  have cop := Totient.coprime_pow hx (gcd_comm_one hx (gcd_prime hp miss)) k
  have forced := gauss hm (gcd_comm_one hm cop) (dvd_congr (mul_comm _ _) h)
  exact le_lt_absurd _ (dvd_le' hm forced (Common.pos_of_one_le hc)) small

private theorem cancel_ordered (p k c A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (small : Γ ⊢[PRAAx] lt c (pw p k))
    (same : Γ ⊢[PRAAx] rem (c*A) (pw p k) ≐ rem (c*B) (pw p k))
    (order : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] rem A p ≐ rem B p := by
  have hm := Common.pos_of_one_le (le_trans hc (le_of_lt small))
  have split := eq_add_of_le order
  have diff := (congrMul (.eqRefl c) split).eqTrans (mul_add _ _ _)
  have big := dvd_congr_left hm.eqSymm (dvd_of_rem_eq
    ((congrAp2 remF (.eqRefl _) hm.eqSymm).eqTrans (same.eqTrans (congrAp2 remF diff hm))))
  have pos := prime_eq_succ_pred hp
  have h := eq_of_dvd' pos (prime_dvd_of_small_factor _ _ _ _ hp hc small big)
  exact (Division.div_mod_add_mul pos).andE₂.eqSymm.eqTrans
    (congrAp2 remF (split.eqTrans (congrAdd (.eqRefl _) h)).eqSymm (.eqRefl _))

theorem cancel_small_scalar (p k c A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (small : Γ ⊢[PRAAx] lt c (pw p k))
    (same : Γ ⊢[PRAAx] rem (c*A) (pw p k) ≐ rem (c*B) (pw p k)) :
    Γ ⊢[PRAAx] rem A p ≐ rem B p := by
  ipra_cases (lt_or_le A B) as [lt,le] with [hp,hc,small,same]
  · exact cancel_ordered _ _ _ _ _ hp hc small same (le_of_lt lt)
  · exact (cancel_ordered _ _ _ _ _ hp hc small same.eqSymm le).eqSymm

/-- Double precision suffices for all positive indices up to d,
including those divisible by p. -/
theorem cancel_index_power (p d j A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j d)
    (same : Γ ⊢[PRAAx] rem (j * pw p j * A) (pw p (d+d)) ≐ rem (j * pw p j * B) (pw p (d+d))) :
    Γ ⊢[PRAAx] rem A p ≐ rem B p := by
  have h₂ : Γ ⊢[PRAAx] le two p := hp.andE₁
  have pos := le_trans Common.one_le_two h₂
  have bound : Γ ⊢[PRAAx] lt j (pw p d) :=
    le_trans (Common.succ_le_succ hd) (le_trans (amplitude_reserve d) (pw_le_pw d h₂))
  have hpow := pw_one_le pos j
  refine cancel_small_scalar _ _ _ _ _ hp (Common.one_le_mul _ _ hj hpow) ?_ same
  refine lt_congr (.eqRefl _) (pw_add p d d).eqSymm ?_
  exact lt_of_lt_of_le (Order.mul_lt_mul_right hpow bound)
    (mul_le_mul_left _ (pw_le_pw_exp pos hd))

#print axioms prime_dvd_of_small_factor
#print axioms cancel_small_scalar
#print axioms cancel_index_power

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation
