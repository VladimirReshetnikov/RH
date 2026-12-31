import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerComponents
import IPRADerivations.Core.InductTactics

/-! # Prime powers at and away from a conductor

Suppose P divides a power of T and is coprime to D. At a prime
dividing P, the full p-part of K is coprime to D and divides
T raised to the valuation of K. Elsewhere P is a unit modulo that
p-part. This includes primes absent from K. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open Valuation (val)
open FactorVector (prime_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left coprime_pow_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem part_cases (p K T P D l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] (dvd p P ⋏ gcd (primePart p K) D ≐ one ⋏ dvd (primePart p K) (pw T (val p K))) ⋎
      (neg (dvd p P) ⋏ gcd P (primePart p K) ≐ one) := by
  ipra_cases (eq_or_ne (rem P p) zero) as [div,miss] with [hp,hc,ht]
  · have cop := Gcd.coprime_divisors hc div (dvd_refl D)
    have base := prime_dvd_pw hp (dvd_trans_all div ht)
    exact .orI₁ (.andI div (.andI (coprime_pow_left cop (val p K))
      (Common.pw_dvd_of_dvd (val p K) base)))
  · exact .orI₂ (.andI miss (coprime_pow_right (Gcd.coprime_symm (gcd_prime hp miss)) (val p K)))

#print axioms part_cases

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
