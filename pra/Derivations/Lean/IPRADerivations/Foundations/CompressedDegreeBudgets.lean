import IPRADerivations.Foundations.MixedColumnValuationBudgets

/-! # Degree-compression inequality budgets

Pure `Foundations/` helpers at arbitrary arity `n` for Horner degree
compression bounds (`m ≤ succ (pred m)`, `pred m < m`, `d ≤ d + d`,
and rank-shifted valuation monotonicity):
- `le_succ_pred_of_one_le`, `le_succ_of_le_self`, `le_double_left`
- `le_one_succ`, `zle_scale_shift_of_le`, `le_pred_lt_of_one_le` -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.CompressedDegreeBudgets

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem succ_pred_eq_self (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] succ (pred m) ≐ m := by
  have split : Γ ⊢[PRAAx] m ≐ succ (monus m one) := (eq_add_of_le hm).eqTrans (by ipra_ring)
  exact (congrSucc ((congrPred split).eqTrans (pred_succ _))).eqTrans split.eqSymm

/-- `1 ≤ m → m ≤ succ (pred m)`. -/
theorem le_succ_pred_of_one_le (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le m (succ (pred m)) :=
  le_congr (.eqRefl m) (succ_pred_eq_self m hm).eqSymm (le_refl m)

/-- `d ≤ succ d`. -/
theorem le_succ_of_le_self (d : PTm n) :
    Γ ⊢[PRAAx] le d (succ d) :=
  le_succ_self d

/-- `d ≤ d + d`. -/
theorem le_double_left (d : PTm n) :
    Γ ⊢[PRAAx] le d (d + d) :=
  le_add_right d d

/-- `1 ≤ succ d`. -/
theorem le_one_succ (d : PTm n) :
    Γ ⊢[PRAAx] le one (succ d) :=
  Common.one_le_succ d

/-- Weaken the upper bound in `S * (r + r) * u ≤ e`. -/
theorem zle_scale_shift_of_le (S r : PTm n) (u e e' : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (ZT.ofNat (S * (r + r)) * u) e)
    (h2 : Γ ⊢[PRAAx] zle e e') :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S * (r + r)) * u) e' := by
  ipra_zle zsl h1 + zsl h2

/-- `1 ≤ m → pred m < m`. -/
theorem le_pred_lt_of_one_le (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (pred m) m :=
  le_congr (.eqRefl (succ (pred m))) (succ_pred_eq_self m hm) (le_refl (succ (pred m)))

#print axioms le_succ_pred_of_one_le
#print axioms le_succ_of_le_self
#print axioms le_double_left
#print axioms le_one_succ
#print axioms zle_scale_shift_of_le
#print axioms le_pred_lt_of_one_le

end LeanProofs.IPRA.Foundations.CompressedDegreeBudgets
