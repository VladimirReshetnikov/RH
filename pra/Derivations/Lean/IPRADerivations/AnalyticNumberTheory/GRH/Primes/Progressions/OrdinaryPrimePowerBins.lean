import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimeBands

/-! Relative separation inside an integer bin (re-exported from
`IPRADerivations.DiophantineNumberTheory.PrimePowerProximity`). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bins_both (H x y u v : PTm n)
    (hx : Γ ⊢[PRAAx] le u x) (hy : Γ ⊢[PRAAx] le v y)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] quo (H*x) u ≐ quo (H*y) v) :
    Γ ⊢[PRAAx] lt (H*(x*v)) (succ H*(y*u)) ⋏ lt (H*(y*u)) (succ H*(x*v)) :=
  PrimePowerProximity.bins_both H x y u v hx hy hu hv he

theorem bins (H x y u v : PTm n)
    (hx : Γ ⊢[PRAAx] le u x) (hy : Γ ⊢[PRAAx] le v y)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (he : Γ ⊢[PRAAx] quo (H*x) u ≐ quo (H*y) v) :
    Γ ⊢[PRAAx] lt (H*(x*v)) (succ H*(y*u)) :=
  PrimePowerProximity.bins H x y u v hx hy hu hv he

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
