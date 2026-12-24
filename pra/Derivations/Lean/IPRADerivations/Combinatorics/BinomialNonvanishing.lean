import IPRADerivations.Combinatorics.BellTouchard
import IPRADerivations.Combinatorics.BinomialIdentities

/-! # Nonvanishing of a binomial row below a prime

Every coefficient in row C divides C!. Multiplication by a power
of a unit preserves nonvanishing modulo the prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.Binomial

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right)
open BellTouchard (not_dvd_fact)
open BinomialIdentities (binom_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q C j d : PTm n}

theorem not_dvd_binom (hq : Γ ⊢[PRAAx] prime q) (hc : Γ ⊢[PRAAx] lt C q)
    (hj : Γ ⊢[PRAAx] le j C) : Γ ⊢[PRAAx] neg (dvd q (binom C j)) := by
  have factor := dvd_of_multiple ((binom_eq hj).eqTrans (mul_comm _ _))
  have live := not_dvd_fact hq C hc
  ipra_enter [hit] with [factor,live]
  exact live.impE (dvd_trans_all hit factor)

theorem not_dvd_scaled_binom (hq : Γ ⊢[PRAAx] prime q) (hc : Γ ⊢[PRAAx] lt C q)
    (hj : Γ ⊢[PRAAx] le j C) (hd : Γ ⊢[PRAAx] neg (dvd q d)) :
    Γ ⊢[PRAAx] neg (dvd q (pw d j * d * binom C j)) := by
  have power := coprime_pow_right (gcd_prime hq hd) (succ j)
  have cop := (Gcd.congrGcd (.eqRefl q) (pw_succ d j).eqSymm).eqTrans power
  have live := not_dvd_binom hq hc hj
  ipra_enter [hit] with [cop,live]
  exact live.impE (Gcd.gauss cop hit)

#print axioms not_dvd_binom
#print axioms not_dvd_scaled_binom

end LeanProofs.IPRA.Combinatorics.Binomial
