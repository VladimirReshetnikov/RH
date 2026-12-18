import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerScale
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerBins

/-! Pigeonhole bin collision for `⌊H · p^i / q^{⌊log_q(p^i)⌋}⌋` (re-exported from
`IPRADerivations.DiophantineNumberTheory.PrimePowerProximity`). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev color (p q H i : PTm n) : PTm n := PrimePowerProximity.color p q H i
abbrev payload (p q H : PTm n) : PTm n := PrimePowerProximity.payload p q H
abbrev paint : PTm 2 := PrimePowerProximity.paint

theorem subst_payload {m : ℕ} (σ : Fin n → PTm m) (p q H : PTm n) :
    Syn.subst σ (payload p q H) = payload (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ H) :=
  PrimePowerProximity.subst_payload σ p q H

theorem paint_at (p q H i : PTm n) :
    Γ ⊢[PRAAx] inst2 paint i (payload p q H) ≐ color p q H i :=
  PrimePowerProximity.paint_at p q H i

theorem color_bound (p q H i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] lt (color p q H i) (H*q) :=
  PrimePowerProximity.color_bound p q H i hp hq h hh

abbrev early (p q H : PTm n) : PTm n := PrimePowerProximity.early p q H
abbrev late (p q H : PTm n) : PTm n := PrimePowerProximity.late p q H

theorem collision (p q H : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) (hh : Γ ⊢[PRAAx] le one H) :
    let i := early p q H
    let j := late p q H
    Γ ⊢[PRAAx] lt i j ⋏ le j (H*q) ⋏ (color p q H i ≐ color p q H j) :=
  PrimePowerProximity.collision p q H hp hq h hh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
