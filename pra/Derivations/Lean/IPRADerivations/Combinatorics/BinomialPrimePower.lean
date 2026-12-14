import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler
import IPRADerivations.Core.LogicTactics

/-! # Interior binomial coefficients in a prime-power row

The absorption identity gives p^e ∣ i · C(p^e,i). If p did not
divide the binomial coefficient, Gauss's lemma would give p^e ∣ i,
which is impossible for 0 < i < p^e. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.Binomial

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrBinom)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gauss dvd_of_eq' dvd_le' gcd_comm_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_dvd_prime_power_binom (p e i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt (succ i) (pw p e)) :
    Γ ⊢[PRAAx] dvd p (binom (pw p e) (succ i)) := by
  let m := pw p e
  let b := binom m (succ i)
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) e
  have lo := Common.le_of_lt_succ (le_congr (.eqRefl _) pos hi)
  have eq : Γ ⊢[PRAAx] b * succ i ≐ m * binom (pred m) i := by
    refine (mul_comm _ _).eqTrans ?_
    exact (congrMul (.eqRefl _) (congrBinom pos (.eqRefl _))).eqTrans
      ((Fermat.absorption lo).eqTrans (congrMul pos.eqSymm (.eqRefl _)))
  refine .orE (eq_or_ne (rem b p) zero) .hyp0 ?_
  have cop := Euler.cop_comm' hp.andE₁.wk (gcd_prime hp.wk (Prf.hyp0 :
    neg (rem b p ≐ zero) :: Γ ⊢[PRAAx] neg (rem b p ≐ zero)))
  have high := Totient.coprime_pow (Euler.pos_of_cop hp.andE₁.wk cop) cop e
  have dv := gauss pos.wk (gcd_comm_one pos.wk high) (dvd_of_eq' pos.wk eq.wk)
  exact le_lt_absurd _ (dvd_le' pos.wk dv (Common.succ_pos _)) hi.wk

#print axioms prime_dvd_prime_power_binom

end LeanProofs.IPRA.Combinatorics.Binomial
