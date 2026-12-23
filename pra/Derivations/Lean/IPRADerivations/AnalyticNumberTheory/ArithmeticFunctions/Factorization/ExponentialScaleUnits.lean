import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerRecovery
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue

/-! # The two exponential scales have prime-to-p denominators

The inert degree is one less than a prime power. In the ramified degree
the extra factor of two requires the prime to be odd. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales

open_ipra
open Primes (prime)
open ModularArithmetic (prime_not_dvd_of_succ_power prime_not_dvd_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem inert_unit (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] neg (dvd p (inertDegree p)) :=
  prime_not_dvd_of_succ_power p two _ hp Common.one_le_two
    ((inert_square p hp).eqTrans (Common.pw_two _).eqSymm)

theorem ramified_unit (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    Γ ⊢[PRAAx] neg (dvd p (ramifiedDegree p)) := by
  refine prime_not_dvd_mul hp (prime_not_dvd_of_succ_power p one (monus p one) hp (le_refl _) ?_)
    (Common.not_dvd_of_lt Common.one_le_two (PhiLower.three_le_of_odd_prime hp odd))
  refine .eqTrans ?_ ((eq_add_of_le (le_trans Common.one_le_two hp.andE₁)).eqSymm.eqTrans
    (Common.pw_one p).eqSymm)
  ipra_ring

#print axioms inert_unit
#print axioms ramified_unit

end LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales
