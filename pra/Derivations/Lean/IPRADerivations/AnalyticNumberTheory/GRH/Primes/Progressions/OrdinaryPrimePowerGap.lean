import IPRADerivations.DiophantineNumberTheory.PrimePowerProximity

/-! Distinctness of powers from distinct primes (re-exported from
`IPRADerivations.DiophantineNumberTheory.PrimePowerProximity`). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unequal_powers (p q a b : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hq : Γ ⊢[PRAAx] Primes.prime q) (h : Γ ⊢[PRAAx] lt p q) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] neg (pw p a ≐ pw q b) :=
  PrimePowerProximity.unequal_powers p q a b hp hq h ha

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
