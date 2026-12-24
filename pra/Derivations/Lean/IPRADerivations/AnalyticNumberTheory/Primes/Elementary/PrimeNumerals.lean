import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Foundations.NumeralPrimes

/-! # Small prime numerals and coprimality -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeNumerals

open_ipra exports
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem p2 : Γ ⊢[PRAAx] prime (num 2 : PTm n) := prime_num 2 1 (by decide) (by decide) (by decide)
theorem p3 : Γ ⊢[PRAAx] prime (num 3 : PTm n) := prime_num 3 1 (by decide) (by decide) (by decide)
theorem p5 : Γ ⊢[PRAAx] prime (num 5 : PTm n) := prime_num 5 2 (by decide) (by decide) (by decide)
theorem p7 : Γ ⊢[PRAAx] prime (num 7 : PTm n) := prime_num 7 2 (by decide) (by decide) (by decide)
theorem p11 : Γ ⊢[PRAAx] prime (num 11 : PTm n) := prime_num 11 3 (by decide) (by decide) (by decide)

theorem coprime_of_lt {a b : ℕ} (ha : Γ ⊢[PRAAx] prime (num a : PTm n))
    (hb : Γ ⊢[PRAAx] prime (num b : PTm n)) (h : a < b) :
    Γ ⊢[PRAAx] gcd (num a : PTm n) (num b) ≐ one :=
  Gcd.gcd_distinct_primes ha hb (Common.ne_of_lt (num_lt h))

#print axioms p2
#print axioms p3
#print axioms p5
#print axioms p7
#print axioms p11
#print axioms coprime_of_lt

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeNumerals
