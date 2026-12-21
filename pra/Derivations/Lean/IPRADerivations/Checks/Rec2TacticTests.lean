import IPRADerivations.Core.Rec2Tactic

/-! # Checks for `ipra_rec2` -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Checks.Rec2TacticTests

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} (x y k : PTm n)

private def seed : PTm 1 := fstT (var 0)
private def update : PTm 3 := var 1 + sndT (var 2) * var 0
private def program : PR 2 := rec2 seed update
private def folded (a b j : PTm n) : PTm n := ap2 program j (pairT a b)

example : Γ ⊢[PRAAx] folded x y zero ≐ x := by
  ipra_rec2

example : Γ ⊢[PRAAx] folded x y (succ k) ≐ (folded x y k + y * k) := by
  ipra_rec2 [update]

example (z : PTm n) (h : Γ ⊢[PRAAx] x ≐ z) : Γ ⊢[PRAAx] folded x y zero ≐ z := by
  ipra_rec2 [seed]
  exact h

private def applyStep (f : PTm 2) : PTm 3 := inst2 f (var 1) (sndT (var 2))

example (f : PTm 2) (p : PTm n) (h : Γ ⊢[PRAAx] p ≐ pairT x y) :
    Γ ⊢[PRAAx] ap2 (rec2 seed (applyStep f)) (succ k) p ≐
      inst2 f (ap2 (rec2 seed (applyStep f)) k p) y := by
  ipra_rec2 [applyStep, subst_inst2] with [h]

example : Γ ⊢[PRAAx] folded x y k ≐ folded x y k := by
  fail_if_success ipra_rec2
  exact .eqRefl _

end LeanProofs.IPRA.Checks.Rec2TacticTests
