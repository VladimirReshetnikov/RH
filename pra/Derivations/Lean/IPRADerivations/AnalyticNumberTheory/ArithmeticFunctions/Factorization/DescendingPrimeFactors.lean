import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.Mobius
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Adjoining prime powers in decreasing order

A bound excluding all smaller prime divisors suffices to adjoin
the next factor coprimely. The new prime becomes the next bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open Primes (prime not_dvd_one_of_prime)
open FactorVector (prime_dvd_pw)
open Mobius (not_dvd_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M N limit : PTm n}

structure Away (Γ : List (Fm PTm n)) (M limit : PTm n) : Prop where
  excludes : ∀ {p : PTm n}, (Γ ⊢[PRAAx] prime p) → (Γ ⊢[PRAAx] lt p limit) → (Γ ⊢[PRAAx] neg (dvd p M))

theorem Away.start (limit : PTm n) : Away Γ one limit :=
  ⟨fun {_} hp _ => not_dvd_one_of_prime hp⟩

theorem Away.coprime (base : Away Γ M limit) (e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] lt p limit) :
    Γ ⊢[PRAAx] gcd (pw p e) M ≐ one :=
  coprime_pow_left (gcd_prime hp (base.excludes hp small)) e

theorem Away.extend (base : Away Γ M limit) (e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] lt p limit) :
    Away Γ (pw p e * M) p := by
  constructor
  intro q hq ltq
  have left := not_dvd_prime hq hp (Common.ne_of_lt ltq)
  have right := base.excludes hq (le_trans ltq (le_of_lt small))
  exact .impI (.orE (euclid_lemma_at hq.wk .hyp0)
    (left.wk.wk.impE (prime_dvd_pw hq.wk.wk .hyp0)) (right.wk.wk.impE .hyp0))

theorem Away.congr (base : Away Γ M limit) (eq : Γ ⊢[PRAAx] M ≐ N) : Away Γ N limit := by
  constructor
  intro p hp small
  exact .impI ((base.excludes hp small).wk.impE (dvd_congr eq.eqSymm.wk .hyp0))

#print axioms Away.start
#print axioms Away.coprime
#print axioms Away.extend
#print axioms Away.congr

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
