import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Foundations.GapDecision

/-! # Signs and squared magnitudes of signed inputs -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedMagnitude

open_ipra
open GapDecision (zabs)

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

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A natural-valued body for the squared magnitudes of a signed input. -/
abbrev absSquare (f : ZB) : PTm 2 :=
  let u := zabs (⟨f.pos, f.neg⟩ : ZT 2)
  u * u

theorem absSquare_at (f : ZB) (i x : PTm n) :
    inst2 f.absSquare i x = zabs (f.val i x) * zabs (f.val i x) := by
  simp only [absSquare, inst2, PTm.subst_mul, subst_zabs, ZT.subst, ZB.val]

/-- Read a squared magnitude using only equality of the signed values. -/
theorem absSquare_of_toZ_eq {f : ZB} {i x : PTm n} {u : ZT n}
    (h : ZT.toZ Γ (f.val i x) = ZT.toZ Γ u) :
    Γ ⊢[PRAAx] inst2 f.absSquare i x ≐ zabs u * zabs u := by
  rw [absSquare_at]
  have e := zabs_congr h
  exact congrMul e e

end LeanProofs.IPRA.ZB
