import IPRADerivations.DiophantineNumberTheory.PrimePowerProximity

/-! Multiplicative separation for prime bands of period `log q` (re-exported from the general
Diophantine module `IPRADerivations.DiophantineNumberTheory.PrimePowerProximity`). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev apart (B x y : PTm n) : Fm PTm n := PrimePowerProximity.apart B x y

theorem multiple (p r B k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le two r) (ne : Γ ⊢[PRAAx] neg (r ≐ p)) (cap : Γ ⊢[PRAAx] le p B) :
    Γ ⊢[PRAAx] apart B p (r*k) :=
  PrimePowerProximity.multiple p r B k hp hr ne cap

theorem scale (B x y c : PTm n) (h : Γ ⊢[PRAAx] apart B x y) :
    Γ ⊢[PRAAx] apart B (x*c) (y*c) :=
  PrimePowerProximity.scale B x y c h

theorem separate (p r B q a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] prime r) (ne : Γ ⊢[PRAAx] neg (r ≐ p))
    (cp : Γ ⊢[PRAAx] le p B) (cr : Γ ⊢[PRAAx] le r B) :
    Γ ⊢[PRAAx] apart B (p*pw q a) (r*pw q b) :=
  PrimePowerProximity.separate p r B q a b hp hr ne cp cr

theorem unique_in_band (p r B q a b s L U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] prime r)
    (cp : Γ ⊢[PRAAx] le p B) (cr : Γ ⊢[PRAAx] le r B)
    (width : Γ ⊢[PRAAx] lt (B*U) (succ B*L))
    (x : Γ ⊢[PRAAx] le L (p*pw q a*s) ⋏ le (p*pw q a*s) U)
    (y : Γ ⊢[PRAAx] le L (r*pw q b*s) ⋏ le (r*pw q b*s) U) :
    Γ ⊢[PRAAx] r ≐ p :=
  PrimePowerProximity.unique_in_band p r B q a b s L U hp hr cp cr width x y

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
