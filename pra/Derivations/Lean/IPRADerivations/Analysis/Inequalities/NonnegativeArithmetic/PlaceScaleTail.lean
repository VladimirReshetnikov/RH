import IPRADerivations.Core.PredecessorBounds

/-! # The final power of the separation scale -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PlaceScale

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {r X c R Q L : PTm n}

theorem tail (X : PTm n) (hr : Γ ⊢[PRAAx] le two r) :
    Γ ⊢[PRAAx] pw X (pred r) ≐ X * pw X (pred (pred r)) := by
  have e := Common.pos_of_one_le (Common.one_le_pred hr)
  exact (congrAp2 powF e (.eqRefl X)).eqTrans
    ((pw_succ X (pred (pred r))).eqTrans (mul_comm _ _))

theorem separate (hc : Γ ⊢[PRAAx] lt (c * c) X)
    (hr : Γ ⊢[PRAAx] le one R) (eq : Γ ⊢[PRAAx] Q ≐ c * R)
    (h : Γ ⊢[PRAAx] le L (c * Q)) :
    Γ ⊢[PRAAx] lt L (X * R) := by
  have e := (congrMul (.eqRefl c) eq).eqTrans (mul_assoc c c R).eqSymm
  exact lt_of_le_of_lt (le_congr (.eqRefl L) e h) (Order.mul_lt_mul_right hr hc)

#print axioms tail
#print axioms separate

end LeanProofs.IPRA.Analysis.PlaceScale
