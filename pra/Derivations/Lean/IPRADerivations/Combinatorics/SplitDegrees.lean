import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.Parity

/-! # Splitting a degree into pairs and singletons

A distinguished element, i pairs and r singletons have degree 1 + 2i + r.
When joining two such decompositions and increasing the total degree by
one, the two extra places can form a pair or remain singletons. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.SplitDegrees

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {i r j b s m : PTm n}

theorem bounds (h : Γ ⊢[PRAAx] one + two*i + r ≐ m) :
    Γ ⊢[PRAAx] lt i m ⋏ lt r m := by
  refine .andI (le_of_eq_add (a := succ i) (d := i+r) (h.eqSymm.eqTrans ?_))
    (le_of_eq_add (a := succ r) (d := two*i) (h.eqSymm.eqTrans ?_)) <;> ipra_ring

theorem shift (h : Γ ⊢[PRAAx] one + two*i + r ≐ m) :
    Γ ⊢[PRAAx] one + two*i + succ r ≐ succ m :=
  (add_succ _ _).eqTrans (congrSucc h)

theorem initial (h : Γ ⊢[PRAAx] one + two*i + r ≐ one) :
    Γ ⊢[PRAAx] (i ≐ zero) ⋏ (r ≐ zero) :=
  let p := bounds h
  .andI (Order.eq_zero_of_lt_one p.andE₁) (Order.eq_zero_of_lt_one p.andE₂)

theorem split (h : Γ ⊢[PRAAx] one + two*i + r ≐ j)
    (g : Γ ⊢[PRAAx] one + two*b + s ≐ monus m j) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] (one + two*succ (i+b) + (r+s) ≐ succ m) ⋏
      (one + two*(i+b) + succ (succ (r+s)) ≐ succ m) := by
  have total := congrSucc ((congrAdd h g).eqTrans (eq_add_of_le (le_of_lt hj)).eqSymm)
  refine .andI (Prf.eqTrans ?_ total) (Prf.eqTrans ?_ total) <;> ipra_ring

#print axioms bounds
#print axioms shift
#print axioms initial
#print axioms split

end LeanProofs.IPRA.Combinatorics.SplitDegrees
