import IPRADerivations.Core.Header
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.Rec2Tactic
import IPRADerivations.Core.SubstCommand

/-! # A backward step in a natural power

For x = z + u the error after the linear term is u² times an
explicit natural number. The recurrence also applies when u = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Algebra.PowerBackwardDifference

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {x z u : PTm n}

private def step : PTm 3 :=
  sndT (var 2) * var 1 + succ (var 0) * pw (fstT (var 2)) (var 0)

def tail (x z e : PTm n) := ap2 (rec2 zero step) e (pairT x z)
ipra_subst tail [subst_ap2,subst_pairT]

theorem tail_zero (x z : PTm n) : Γ ⊢[PRAAx] tail x z zero ≐ zero := by
  ipra_rec2

theorem tail_succ (x z e : PTm n) :
    Γ ⊢[PRAAx] tail x z (succ e) ≐ z * tail x z e + succ e * pw x e := by
  ipra_rec2 [step,pw]

private theorem advance {e : PTm n} (h : Γ ⊢[PRAAx] x ≐ z+u)
    (ih : Γ ⊢[PRAAx] pw x (succ e) + u*u*tail x z e ≐ pw z (succ e) + succ e*u*pw x e) :
    Γ ⊢[PRAAx] pw x (succ (succ e)) + u*u*tail x z (succ e) ≐
      pw z (succ (succ e)) + succ (succ e)*u*pw x (succ e) := by
  ipra_lc natEq (pw_succ (Γ := Γ) x (succ e)) - natEq (pw_succ (Γ := Γ) z (succ e)) +
    𝔞 (u*u) * natEq (tail_succ (Γ := Γ) x z e) + 𝔞 z * natEq ih +
    (𝔞 (pw x (succ e)) - 𝔞 (succ e*u*pw x e)) * natEq h -
    𝔞 (succ e*u) * natEq (pw_succ (Γ := Γ) x e)

theorem expansion (e : PTm n) (h : Γ ⊢[PRAAx] x ≐ z+u) :
    Γ ⊢[PRAAx] pw x (succ e) + u*u*tail x z e ≐ pw z (succ e) + succ e*u*pw x e := by
  ipra_induct e using [subst_tail,pw,subst_ap2]
  · ipra_lc natEq (pw_one (Γ := Γ) x) - natEq (pw_one (Γ := Γ) z) + natEq h +
      𝔞 (u*u) * natEq (tail_zero (Γ := Γ) x z) - 𝔞 u * natEq (pw_zero (Γ := Γ) x)
  · ipra_step [ih] with [h] using [subst_tail,pw,subst_ap2]
    exact advance h ih

#print axioms subst_tail
#print axioms tail_zero
#print axioms tail_succ
#print axioms expansion

end LeanProofs.IPRA.Algebra.PowerBackwardDifference
