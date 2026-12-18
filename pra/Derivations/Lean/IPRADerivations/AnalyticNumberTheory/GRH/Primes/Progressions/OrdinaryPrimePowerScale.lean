import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimeBands

/-! Integer part `⌊log_q(p^i)⌋` by bounded search (re-exported from
`IPRADerivations.DiophantineNumberTheory.PrimePowerProximity`). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev threshold : PTm 2 := PrimePowerProximity.threshold
abbrev exponent (p q i : PTm n) : PTm n := PrimePowerProximity.exponent p q i

theorem subst_exponent {m : ℕ} (σ : Fin n → PTm m) (p q i : PTm n) :
    Syn.subst σ (exponent p q i) = exponent (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ i) :=
  PrimePowerProximity.subst_exponent σ p q i

theorem threshold_at (q x i : PTm n) :
    Γ ⊢[PRAAx] inst2 threshold i (pairT q x) ≐ monus (succ x) (pw q (succ i)) :=
  PrimePowerProximity.threshold_at q x i

theorem exponent_bounds (p q i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) :
    let j := exponent p q i
    Γ ⊢[PRAAx] le j i ⋏ le (pw q j) (pw p i) ⋏ lt (pw p i) (pw q j*q) :=
  PrimePowerProximity.exponent_bounds p q i hp hq h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
