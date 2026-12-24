import IPRADerivations.Core.EuclidLemma

/-! # Cancellation and divisibility for distinct primes

If a prime divides a product but does not divide its first factor,
it divides the second. In particular, the product of two distinct
prime divisors divides the same number. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Primes

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q a c : PTm n}

theorem prime_pos (hp : Γ ⊢[PRAAx] prime p) : Γ ⊢[PRAAx] le one p :=
  le_of_lt hp.andE₁

theorem strip_prime (hq : Γ ⊢[PRAAx] prime q) (ne : Γ ⊢[PRAAx] neg (dvd q a))
    (d : Γ ⊢[PRAAx] dvd q (a*c)) : Γ ⊢[PRAAx] dvd q c :=
  Gcd.gauss (gcd_prime hq ne) d

theorem source_prime (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) : Γ ⊢[PRAAx] neg (dvd q p) :=
  .impI (ne.wk.impE (prime_eq_of_dvd hp.wk hq.andE₁.wk Prf.hyp0))

theorem joint_divisor (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ne : Γ ⊢[PRAAx] neg (q ≐ p)) (a : Γ ⊢[PRAAx] dvd p c) (b : Γ ⊢[PRAAx] dvd q c) :
    Γ ⊢[PRAAx] dvd (p*q) c := by
  have e := factor_of_dvd a
  have f := strip_prime hq (source_prime hp hq ne) (dvd_congr e b)
  exact dvd_congr e.eqSymm (dvd_mul_pair (dvd_refl p) f)

#print axioms prime_pos
#print axioms strip_prime
#print axioms source_prime
#print axioms joint_divisor

end LeanProofs.IPRA.AnalyticNumberTheory.Primes
