import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.BinderTactics

/-! # Recovering an integer from its absolute value and a sign -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedMagnitude

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signed (negative : Bool) (g : PTm n) : ZT n := if negative then -ZT.ofNat g else ZT.ofNat g

/-- The two cases overlap at zero. -/
theorem sign_cases (f : ZT n) :
    Γ ⊢[PRAAx] ZT.eq f (signed false (zabs f)) ⋎ ZT.eq f (signed true (zabs f)) := by
  refine .orE (le_total f.neg f.pos) (.orI₁ ?_) (.orI₂ ?_)
  · ipra_branch h
    have z : le f.neg f.pos :: Γ ⊢[PRAAx] monus f.neg f.pos ≐ zero := h
    change le f.neg f.pos :: Γ ⊢[PRAAx]
      f.pos+zero ≐ (monus f.pos f.neg+monus f.neg f.pos)+f.neg
    ipra_lc natEq (eq_add_of_le h) - natEq z
  · ipra_branch h
    have z : le f.pos f.neg :: Γ ⊢[PRAAx] monus f.pos f.neg ≐ zero := h
    change le f.pos f.neg :: Γ ⊢[PRAAx]
      f.pos+(monus f.pos f.neg+monus f.neg f.pos) ≐ zero+f.neg
    ipra_lc natEq z - natEq (eq_add_of_le h)

#print axioms sign_cases

end LeanProofs.IPRA.Foundations.SignedMagnitude
