import IPRADerivations.Combinatorics.SplitDegrees

/-! # The remaining singletons in a degree split

After reserving the distinguished element, at most h pairs fit in either
2h or 2h + 1 places. Each unused pair contributes two singletons. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.SplitDegrees

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {e h i r : PTm n}

private theorem pair_count (g : Γ ⊢[PRAAx] le (one + two*i + r) (succ (one + two*h))) :
    Γ ⊢[PRAAx] le i h := by
  refine Order.le_of_lt_succ (Order.lt_of_mul_lt_mul_left (c := two) ?_)
  refine le_congr ?_ ?_ (le_trans (le_add_right _ _) g) <;> ipra_ring

theorem odd_degree (g : Γ ⊢[PRAAx] one + two*i + r ≐ one + two*h) :
    Γ ⊢[PRAAx] le i h ⋏ (r ≐ monus h i + monus h i) := by
  have hi := pair_count (le_trans (Order.le_of_eq g) (le_succ_self _))
  refine .andI hi (add_left_cancel (a := one + two*i) (g.eqTrans ?_))
  refine (congrAdd (.eqRefl one) (congrMul (.eqRefl two) (eq_add_of_le hi))).eqTrans ?_
  ipra_ring

theorem even_degree (g : Γ ⊢[PRAAx] one + two*i + r ≐ succ (one + two*h)) :
    Γ ⊢[PRAAx] le i h ⋏ (r ≐ succ (monus h i + monus h i)) := by
  have hi := pair_count (Order.le_of_eq g)
  refine .andI hi (add_left_cancel (a := one + two*i) (g.eqTrans ?_))
  refine (congrSucc (congrAdd (.eqRefl one) (congrMul (.eqRefl two) (eq_add_of_le hi)))).eqTrans ?_
  ipra_ring

theorem degree_cases (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] (e ≐ one + two*half (pred e)) ⋎ (e ≐ succ (one + two*half (pred e))) := by
  have start : Γ ⊢[PRAAx] e ≐ one + pred e :=
    (eq_add_of_le he).eqTrans (congrAdd (.eqRefl one)
      ((monus_succ e zero).eqTrans (congrPred (monus_zero e))))
  refine .orE (even_or_odd (pred e)) ?_ ?_
  · exact .orI₁ (start.wk.eqTrans (congrAdd (.eqRefl one) Prf.hyp0))
  · refine .orI₂ (start.wk.eqTrans ((congrAdd (.eqRefl one) Prf.hyp0).eqTrans ?_))
    ipra_ring

#print axioms odd_degree
#print axioms even_degree
#print axioms degree_cases

end LeanProofs.IPRA.Combinatorics.SplitDegrees
