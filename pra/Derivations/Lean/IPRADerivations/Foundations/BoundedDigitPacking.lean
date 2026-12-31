import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.FiniteSetClosed

/-! # Equality of packed words with bounded digits

The finite-set table code reduces each entry modulo its radix. On
words whose digits already lie below that radix it detects equality
of the entries themselves. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedDigitPacking

open_ipra
open FiniteSetExponential (code ev_curry_of_lt)
open FiniteSetCategory (code_congr)
open FiniteSetClosed (dg_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W : PTm 2} {N m x y j : PTm n}

def smallDigits (W : PTm 2) (N m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (inst2 W (var 0) (Syn.shift x)) (Syn.shift m))

def equalDigits (W : PTm 2) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 W (var 0) (Syn.shift x) ≐ inst2 W (var 0) (Syn.shift y))

ipra_subst smallDigits [subst_inst2]
ipra_subst equalDigits [subst_inst2]

theorem small_digits_at (h : Γ ⊢[PRAAx] smallDigits W N m x) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (inst2 W j x) m := by
  ipra_elim h at j with [hj] using [smallDigits,subst_inst2]

theorem equal_digits_at (h : Γ ⊢[PRAAx] equalDigits W N x y) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 W j x ≐ inst2 W j y := by
  ipra_elim h at j with [hj] using [equalDigits,subst_inst2]

theorem code_iff (W : PTm 2) (N m x y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hx : Γ ⊢[PRAAx] smallDigits W N m x)
    (hy : Γ ⊢[PRAAx] smallDigits W N m y) :
    Γ ⊢[PRAAx] Fm.iff (code W N m x ≐ code W N m y) (equalDigits W N x y) := by
  refine .iffI ?_ ?_
  · ipra_enter [e,hj] with [hm,hx,hy] using [equalDigits,subst_smallDigits,subst_inst2,
      FiniteSetExponential.code,subst_ap2,subst_pairT]
    have pos := Common.pos_of_one_le hm
    exact (ev_curry_of_lt W pos hj (small_digits_at hx hj)).eqSymm.eqTrans
      ((dg_congr (.eqRefl _) e).eqTrans (ev_curry_of_lt W pos hj (small_digits_at hy hj)))
  ipra_enter [e]
  exact code_congr W W (.allImpI (congrAp2 remF e.allImpOpen (.eqRefl _)))

#print axioms subst_smallDigits
#print axioms subst_equalDigits
#print axioms small_digits_at
#print axioms equal_digits_at
#print axioms code_iff

end LeanProofs.IPRA.Foundations.BoundedDigitPacking
