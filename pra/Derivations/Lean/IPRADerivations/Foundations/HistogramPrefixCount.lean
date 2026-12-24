import IPRADerivations.Foundations.NaturalHistogram

/-! # Histogram counts on successive prefixes

Extending the prefix by one changes just the count of the key
at the new address. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem count_zero (g : PTm 2) (y u : PTm n) :
    Γ ⊢[PRAAx] count g zero y u ≐ zero :=
  (count_sum g zero y u).eqTrans (sum_zero _ _)

theorem count_succ (g : PTm 2) (J y u : PTm n) :
    Γ ⊢[PRAAx] count g (succ J) y u ≐ count g J y u + eqb (inst2 g J y) u := by
  refine (count_sum _ _ _ _).eqTrans ((sum_succ _ _ _).eqTrans ?_)
  exact congrAdd (count_sum g J y u).eqSymm (indicator_at g u J y)

variable {g : PTm 2} {J y u : PTm n}

theorem count_take (hit : Γ ⊢[PRAAx] inst2 g J y ≐ u) :
    Γ ⊢[PRAAx] count g (succ J) y u ≐ succ (count g J y u) :=
  (count_succ _ _ _ _).eqTrans
    ((congrAdd (.eqRefl _) (eqb_of_eq hit)).eqTrans (succ_eq_add_one _).eqSymm)

theorem count_skip (miss : Γ ⊢[PRAAx] neg (inst2 g J y ≐ u)) :
    Γ ⊢[PRAAx] count g (succ J) y u ≐ count g J y u :=
  (count_succ _ _ _ _).eqTrans
    ((congrAdd (.eqRefl _) (eqb_of_ne miss)).eqTrans (add_zero _))

#print axioms count_zero
#print axioms count_succ
#print axioms count_take
#print axioms count_skip

end LeanProofs.IPRA.Foundations.NaturalHistogram
