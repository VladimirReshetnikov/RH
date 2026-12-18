import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerColors

/-! Common-power cancellation in pigeonhole collisions (re-exported from
`IPRADerivations.DiophantineNumberTheory.PrimePowerProximity`). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exponent_mono (p q i j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) (ij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (exponent p q i) (exponent p q j) :=
  PrimePowerProximity.exponent_mono p q i j hp hq h ij

theorem cancel_powers (p q H i j u v : PTm n)
    (ij : Γ ⊢[PRAAx] le i j) (uv : Γ ⊢[PRAAx] le u v)
    (a : Γ ⊢[PRAAx] lt (H*(pw p i*pw q v)) (succ H*(pw p j*pw q u)))
    (b : Γ ⊢[PRAAx] lt (H*(pw p j*pw q u)) (succ H*(pw p i*pw q v))) :
    let x := pw p (monus j i)
    let y := pw q (monus v u)
    Γ ⊢[PRAAx] lt (H*x) (succ H*y) ⋏ lt (H*y) (succ H*x) :=
  PrimePowerProximity.cancel_powers p q H i j u v ij uv a b

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
