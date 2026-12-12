import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorProgressionCount

/-! Separate powers from distinct prime bands. Only the first
exponent needs to be positive. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unequal_powers (p q a b : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hq : Γ ⊢[PRAAx] Primes.prime q) (h : Γ ⊢[PRAAx] lt p q) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] neg (pw p a ≐ pw q b) := by
  ipra_enter [eq] with [hp,hq,h,ha]
  exact (Common.ne_of_lt h).impE (ComparatorProgressionCount.prime_power_components hp hq ha eq).andE₁

#print axioms unequal_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
