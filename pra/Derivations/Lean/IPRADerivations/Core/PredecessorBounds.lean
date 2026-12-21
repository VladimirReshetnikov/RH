import IPRADerivations.Core.CommonLemmas

/-! # Bounds on the truncated predecessor

The strict hypothesis in `le_pred_of_lt` also gives the positivity needed
to recover the original number by taking the successor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Common

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b : PTm n}

theorem predecessor_le (b : PTm n) : Γ ⊢[PRAAx] le (pred b) b := by
  refine .orE (zero_or_succ b) ?_ ?_
  · exact le_congr ((congrPred Prf.hyp0).eqTrans pred_zero).eqSymm Prf.hyp0.eqSymm (le_refl zero)
  exact le_of_lt (pred_lt Prf.hyp0)

theorem le_pred_of_lt (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] le a (pred b) :=
  le_of_lt_succ (le_congr (.eqRefl _) (pos_of_one_le (le_trans (one_le_succ a) h)) h)

theorem one_le_pred (h : Γ ⊢[PRAAx] le two b) : Γ ⊢[PRAAx] le one (pred b) :=
  le_pred_of_lt h

theorem succ_pred_le (b : PTm n) : Γ ⊢[PRAAx] le (succ (pred b)) (succ b) :=
  Order.lt_succ_of_le (predecessor_le b)

#print axioms succ_pred_le
#print axioms predecessor_le
#print axioms le_pred_of_lt
#print axioms one_le_pred

end LeanProofs.IPRA.Common
